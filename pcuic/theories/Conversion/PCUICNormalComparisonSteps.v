(* Distributed under the terms of the MIT license. *)
(** Comparison steps for types, proofs, functions, constructors, neutral
    applications, recursive blocks, contexts, and cases. The parent size may
    equal the induction bound; child comparison hypotheses apply only at
    strictly smaller sizes. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICEquality
  PCUICCumulativitySpec PCUICLiftSubst PCUICAnnotatedTypingUnique PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingBoundary PCUICAnnotatedProjection
  PCUICWeakeningTyp PCUICClosedTyp PCUICWfUniverses PCUICSigmaCalculus PCUICGlobalEnv PCUICContextConversionTyp PCUICCases PCUICCtxInst PCUICRenameTyp
  PCUICAnnotatedSpine PCUICCaseInstantiation PCUICBranchInstantiation PCUICSubstitution PCUICClosed
  PCUICContextSubst PCUICSubstCongr PCUICSubslet PCUICInstDef PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC Require Import PCUICUnivSubst.
From MetaRocq.PCUIC Require PCUICAnnotatedBeta PCUICProofSubstitution PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Typing Require Import PCUICUnivInstanceCongr.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalSound PCUICNormalRenaming PCUICNormalFormEquality
  PCUICNormalComplete PCUICNormalInjectivity PCUICNormalStructuralComplete
  PCUICNormalReductionComplete PCUICNormalValueInjectivity PCUICConstructorObserver PCUICAlphaCase
  PCUICSortClassAgreement PCUICNormalAppInjectivity.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalSound PCUICWeakeningConv.
From Stdlib Require Import ssreflect ssrbool Lia.
Import TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition type_comparison_below {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) k : Type :=
  forall n, nf_size n < k -> forall Γ Δ A B m s s' R,
    normal_ctx_bridge Σ Γ Δ ->
    deep_type Σ Γ A n s -> deep_type Σ Δ B m s' ->
    cumulSpec0 typing Σ Γ Conv A B (tSort R) ->
    normal_form_eqb Σ n m = true.

Definition term_comparison_below {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) k : Type :=
  forall n, nf_size n < k -> forall Γ Δ t u A B m nA mA s s' T,
    normal_ctx_bridge Σ Γ Δ ->
    deep_normal Σ Γ t n A nA s -> deep_normal Σ Δ u m B mA s' ->
    cumulSpec0 typing Σ Γ Conv t u T ->
    (∑ S, cumulSpec0 typing Σ Γ Conv A B (tSort S)) ->
    normal_form_eqb Σ n m = true.

Definition neutral_comparison_below {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) k : Type :=
  forall n, nf_size n < k -> forall Γ Δ t u A B m s s',
    normal_ctx_bridge Σ Γ Δ ->
    deep_neutral Σ Γ t n A s -> deep_neutral Σ Δ u m B s' ->
    declarative_neutral_agree Σ Γ t u ->
    normal_form_eqb Σ n m = true.

Definition spine_entry_declarative_agreement {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (Γ : context) (a b : app_annot) : Type :=
  eq_binder_annot a.(aa_name) b.(aa_name) ×
  compare_sort Σ Conv a.(aa_sdom) b.(aa_sdom) ×
  compare_sort Σ Conv a.(aa_scod) b.(aa_scod) ×
  cumulSpec0 typing Σ Γ Conv a.(aa_dom) b.(aa_dom) (tSort a.(aa_sdom)) ×
  cumulSpec0 typing Σ (Γ ,, vass a.(aa_name) a.(aa_sdom) a.(aa_dom))
    Conv a.(aa_cod) b.(aa_cod) (tSort a.(aa_scod)) ×
  cumulSpec0 typing Σ Γ Conv a.(aa_arg) b.(aa_arg) a.(aa_dom).


(** Decomposing source agreement retains conversions of the annotations in
    each application, as well as agreement of the unapplied heads. *)
Lemma declarative_agreement_decompose_app_rec {cf : checker_flags} {gc : GuardChecker} {Σ Γ t u} :
  declarative_neutral_agree Σ Γ t u ->
  forall args args', All2 (spine_entry_declarative_agreement Σ Γ) args args' ->
    declarative_neutral_agree Σ Γ
      (decompose_app_rec t args).1 (decompose_app_rec u args').1 ×
    All2 (spine_entry_declarative_agreement Σ Γ)
      (decompose_app_rec t args).2 (decompose_app_rec u args').2.
Proof.
  intro agreement. induction agreement; intros tail tail' tails; cbn;
    try solve [split; [econstructor; eassumption|exact tails]].
  apply IHagreement. constructor; [|exact tails].
  unfold spine_entry_declarative_agreement. cbn.
  repeat split; try assumption.
Qed.

Lemma observer_app_spine_arguments tel s T σ args :
  context_assumptions tel = #|args| ->
  map aa_arg (app_spine_tel tel s T σ args) = args.
Proof.
  induction tel as [|[na [b|] A sd] tel ih] in σ, args |- *; cbn.
  - destruct args; [reflexivity|discriminate].
  - intro count. now apply ih.
  - destruct args as [|a args]; [discriminate|].
    intro count. cbn in count. cbn. f_equal. apply ih. lia.
Qed.

(** The arguments of two annotated spines over the same telescope compare
    along that telescope: each entry records its declared domain, instantiated
    by the left-hand arguments taken so far. *)
Lemma app_spine_tel_cumul_ctx_inst {P : context -> term -> term -> term -> Type} {Γ} tel s T :
  forall σ σ' args args',
  context_assumptions tel = #|args| -> context_assumptions tel = #|args'| ->
  All2 (fun e e' => P Γ e.(aa_arg) e'.(aa_arg) e.(aa_dom))
    (app_spine_tel tel s T σ args) (app_spine_tel tel s T σ' args') ->
  cumul_ctx_inst P Γ args args' (subst_telescope σ 0 tel).
Proof.
  induction tel as [|[na [b|] A sd] tel ih]; intros σ σ' args args' count count' entries.
  - destruct args, args'; cbn in count, count'; try discriminate. constructor.
  - rw subst_telescope_cons. cbn in count, count', entries |- *.
    constructor.
    change (subst_telescope σ 1 tel) with (subst_telescope σ (#|[subst σ 0 b]| + 0) tel).
    rw -subst_app_telescope. exact (ih _ _ _ _ count count' entries).
  - destruct args as [|a args]; destruct args' as [|a' args']; cbn in count, count';
      try discriminate.
    cbn in entries. depelim entries.
    rw subst_telescope_cons. cbn.
    constructor; [exact p|].
    change (subst_telescope σ 1 tel) with (subst_telescope σ (#|[a]| + 0) tel).
    rw -subst_app_telescope. exact (ih (a :: σ) (a' :: σ') args args' ltac:(cbn in count; lia) ltac:(cbn in count'; lia) entries).
Qed.

(** The spine form of the observer: two agreeing applications of annotated
    spines over one telescope compare their arguments along it. *)
Lemma observer_declarative_spine_telescope {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} {Γ f g Δ s T args args'} :
  isApp f = false -> isApp g = false ->
  context_assumptions Δ = #|args| -> context_assumptions Δ = #|args'| ->
  declarative_neutral_agree Σ Γ (mkApps f (app_spine Δ s T args))
    (mkApps g (app_spine Δ s T args')) ->
  cumul_ctx_inst (fun Ξ a b A => cumulSpec0 typing Σ Ξ Conv a b A) Γ args args'
    (List.rev Δ).
Proof.
  intros head head' count count' agreement.
  pose proof (declarative_agreement_decompose_app_rec agreement [] [] All2_nil) as decomposed.
  change (declarative_neutral_agree Σ Γ (decompose_app (mkApps f (app_spine Δ s T args))).1
    (decompose_app (mkApps g (app_spine Δ s T args'))).1 ×
    All2 (spine_entry_declarative_agreement Σ Γ)
      (decompose_app (mkApps f (app_spine Δ s T args))).2
      (decompose_app (mkApps g (app_spine Δ s T args'))).2) in decomposed.
  rw (decompose_app_mkApps f _ ltac:(now rw head))
    (decompose_app_mkApps g _ ltac:(now rw head')) in decomposed.
  rw -(subst_telescope_empty 0 (List.rev Δ)).
  unfold app_spine in decomposed.
  eapply (app_spine_tel_cumul_ctx_inst _ s T [] []);
    [rw context_assumptions_rev; exact count|rw context_assumptions_rev; exact count'|].
  eapply All2_impl; [exact decomposed.2|].
  intros a b entry. exact entry.2.2.2.2.2.
Qed.

(** A neutral head that is not a quotient constant stays neutral under any
    arguments; a quotient eliminator would reduce at its matched argument. *)
Lemma observer_whne_mkApps {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {Γ f} :
  whne Σ Γ f -> isFixApp f = false -> quot_kind_of Σ (head f) = None ->
  forall args, whne Σ Γ (mkApps f args).
Proof.
  intros neutral ordinary plain args. induction args using rev_ind.
  - exact neutral.
  - rw mkApps_app. destruct x as [na sa sb A B a]. cbn.
    apply dn_whne_app; [exact IHargs| |].
    + unfold isFixApp in ordinary |- *. now rw head_mkApps.
    + unfold quot_eliminator_headb. pose proof (head_mkApps f args) as hd.
      unfold head in hd. destruct (decompose_app (mkApps f args)) as [h l].
      cbn in hd. subst h. rw plain. reflexivity.
Qed.

Lemma observer_declarative_spine_arguments {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {Γ f g args args'} :
  isApp f = false -> isApp g = false ->
  declarative_neutral_agree Σ Γ (mkApps f args) (mkApps g args') ->
  All2 (fun a b => ∑ T, cumulSpec0 typing Σ Γ Conv a b T)
    (map aa_arg args) (map aa_arg args').
Proof.
  intros head head' agreement.
  pose proof (declarative_agreement_decompose_app_rec agreement [] [] All2_nil) as decomposed.
  change (declarative_neutral_agree Σ Γ (decompose_app (mkApps f args)).1
    (decompose_app (mkApps g args')).1 ×
    All2 (spine_entry_declarative_agreement Σ Γ)
      (decompose_app (mkApps f args)).2 (decompose_app (mkApps g args')).2) in decomposed.
  rw (decompose_app_mkApps f args ltac:(now rw head))
    (decompose_app_mkApps g args' ltac:(now rw head')) in decomposed.
  apply All2_map. eapply All2_impl; [exact decomposed.2|].
  intros a b agreementEntry. exact (_; agreementEntry.2.2.2.2.2).
Qed.

Lemma declarative_fix_spine_agreement {cf : checker_flags} {gc : GuardChecker}
    {Σ Γ defs defs' idx args args'} :
  declarative_neutral_agree Σ Γ
    (mkApps (tFix defs idx) args) (mkApps (tFix defs' idx) args') ->
  cumul_mfixpoint (fun Ξ t u T => cumulSpec0 typing Σ Ξ Conv t u T)
    (compare_sort Σ Conv) Γ defs defs' ×
  All2 (spine_entry_declarative_agreement Σ Γ) args args'.
Proof.
  intro agreement.
  pose proof (declarative_agreement_decompose_app_rec agreement [] []
    All2_nil) as decomposed.
  change (declarative_neutral_agree Σ Γ
    (decompose_app (mkApps (tFix defs idx) args)).1
    (decompose_app (mkApps (tFix defs' idx) args')).1 ×
    All2 (spine_entry_declarative_agreement Σ Γ)
      (decompose_app (mkApps (tFix defs idx) args)).2
      (decompose_app (mkApps (tFix defs' idx) args')).2) in decomposed.
  rw !decompose_app_mkApps in decomposed; try reflexivity.
  destruct decomposed as [heads spines]. cbn in heads, spines.
  destruct (declarative_neutral_fix_left heads) as (mf & node & blocks).
  noconf node. exact (blocks, spines).
Qed.

Lemma declarative_fix_spine_left {cf : checker_flags} {gc : GuardChecker}
    {Σ Γ defs idx args u} :
  declarative_neutral_agree Σ Γ (mkApps (tFix defs idx) args) u ->
  ∑ defs' args', u = mkApps (tFix defs' idx) args' ×
    cumul_mfixpoint (fun Ξ t v T => cumulSpec0 typing Σ Ξ Conv t v T)
      (compare_sort Σ Conv) Γ defs defs' ×
    All2 (spine_entry_declarative_agreement Σ Γ) args args'.
Proof.
  intro agreement.
  pose proof (declarative_agreement_decompose_app_rec agreement [] []
    All2_nil) as decomposed.
  change (declarative_neutral_agree Σ Γ
    (decompose_app (mkApps (tFix defs idx) args)).1 (decompose_app u).1 ×
    All2 (spine_entry_declarative_agreement Σ Γ)
      (decompose_app (mkApps (tFix defs idx) args)).2 (decompose_app u).2)
    in decomposed.
  rw (decompose_app_mkApps (tFix defs idx) args eq_refl) in decomposed.
  destruct decomposed as [heads spines]. cbn in heads, spines.
  destruct (declarative_neutral_fix_left heads) as (defs' & node & blocks).
  exists defs', (decompose_app u).2. split; [|exact (blocks, spines)].
  pose proof (mkApps_decompose_app u) as shape.
  now rw node in shape.
Qed.

(** Cofixpoint application agreement exposes the selected definition,
    the recursive block, and every application annotation. *)
Lemma declarative_cofix_spine_left {cf : checker_flags} {gc : GuardChecker}
    {Σ Γ defs idx args u} :
  declarative_neutral_agree Σ Γ (mkApps (tCoFix defs idx) args) u ->
  ∑ defs' args', u = mkApps (tCoFix defs' idx) args' ×
    cumul_mfixpoint (fun Ξ t v T => cumulSpec0 typing Σ Ξ Conv t v T)
      (compare_sort Σ Conv) Γ defs defs' ×
    All2 (spine_entry_declarative_agreement Σ Γ) args args'.
Proof.
  intro agreement.
  pose proof (declarative_agreement_decompose_app_rec agreement [] []
    All2_nil) as decomposed.
  change (declarative_neutral_agree Σ Γ
    (decompose_app (mkApps (tCoFix defs idx) args)).1 (decompose_app u).1 ×
    All2 (spine_entry_declarative_agreement Σ Γ)
      (decompose_app (mkApps (tCoFix defs idx) args)).2 (decompose_app u).2)
    in decomposed.
  rw (decompose_app_mkApps (tCoFix defs idx) args eq_refl) in decomposed.
  destruct decomposed as [heads spines]. cbn in heads, spines.
  destruct (declarative_neutral_cofix_left heads) as (defs' & node & blocks).
  exists defs', (decompose_app u).2. split; [|exact (blocks, spines)].
  pose proof (mkApps_decompose_app u) as shape.
  now rw node in shape.
Qed.

(** Declaration conversion in the left ambient context, following each
    telescope from its oldest declaration to its newest declaration. *)
Definition context_declarative_agreement {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (Γ : context) : context -> context -> Type :=
  All2_fold (fun Θ Θ' => All_decls_alpha_pb Conv (compare_sort Σ Conv)
    (fun pb t u T => cumulSpec0 typing Σ (Γ ,,, Θ) pb t u T)).

Lemma context_declarative_agreement_of_conv_ctx {cf : checker_flags} {gc : GuardChecker}
    {Σ Γ Θ Θ'} :
  conv_ctx Σ (Γ ,,, Θ) (Γ ,,, Θ') ->
  context_declarative_agreement Σ Γ Θ Θ'.
Proof.
  intro converted.
  pose proof (cumul_ctx_pb_undec converted) as plain.
  unfold cumul_pb_context in plain.
  destruct (All2_fold_app_inv_l Γ Γ Θ Θ' eq_refl plain) as [_ extension].
  exact extension.
Qed.

Inductive branches_declarative_agreement {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (Γ : context) ind md id p p' :
    nat -> list constructor_body -> list (branch term) -> list (branch term) -> Type :=
| bda_nil k : branches_declarative_agreement Σ Γ ind md id p p' k [] [] []
| bda_cons k cd ctors br brs br' brs' :
    let Θ := case_branch_context ind md p (forget_types br.(bcontext)) cd in
    let Θ' := case_branch_context ind md p' (forget_types br'.(bcontext)) cd in
    conv_ctx Σ (Γ ,,, Θ) (Γ ,,, Θ') ->
    (∑ T, cumulSpec0 typing Σ (Γ ,,, Θ) Conv br.(bbody) br'.(bbody) T) ->
    (∑ S, cumulSpec0 typing Σ (Γ ,,, Θ) Conv
      (case_branch_type ind md id p br
        (case_motive (case_predicate_context ind md id p) p) k cd).2
      (case_branch_type ind md id p' br'
        (case_motive (case_predicate_context ind md id p') p') k cd).2
      (tSort S)) ->
    branches_declarative_agreement Σ Γ ind md id p p' (S k) ctors brs brs' ->
    branches_declarative_agreement Σ Γ ind md id p p' k
      (cd :: ctors) (br :: brs) (br' :: brs').

(** ** Argument walks

    Two argument lists walking two telescopes in step.  Each assumption pairs
    the two declared types, convertible at a sort, with the two arguments,
    convertible at some type; each let consumes no argument and contributes
    its own body on each side. *)
Inductive args_walk {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
    (Γ : context) : list term -> list term -> context -> context -> Type :=
| aw_nil : args_walk Σ Γ [] [] [] []
| aw_ass na na' s s' A A' a a' args args' Ξ Ξ' :
    (∑ S, cumulSpec0 typing Σ Γ Conv A A' (tSort S)) ->
    (∑ T, cumulSpec0 typing Σ Γ Conv a a' T) ->
    args_walk Σ Γ args args' (subst_telescope [a] 0 Ξ) (subst_telescope [a'] 0 Ξ') ->
    args_walk Σ Γ (a :: args) (a' :: args') (vass na s A :: Ξ) (vass na' s' A' :: Ξ')
| aw_def na na' s s' b b' A A' args args' Ξ Ξ' :
    args_walk Σ Γ args args' (subst_telescope [b] 0 Ξ) (subst_telescope [b'] 0 Ξ') ->
    args_walk Σ Γ args args' (vdef na s b A :: Ξ) (vdef na' s' b' A' :: Ξ').

(** The ambient context of a walk changes along any map of conversions. *)
Lemma args_walk_impl {cf : checker_flags} {gc : GuardChecker} {Σ Γ Γ' args args' Ξ Ξ'} :
  args_walk Σ Γ args args' Ξ Ξ' ->
  (forall t u T, cumulSpec0 typing Σ Γ Conv t u T -> cumulSpec0 typing Σ Γ' Conv t u T) ->
  args_walk Σ Γ' args args' Ξ Ξ'.
Proof.
  intros walk h. induction walk.
  - constructor.
  - destruct s0 as [S types]. destruct s1 as [T terms].
    apply aw_ass; [exact (S; h _ _ _ types)|exact (T; h _ _ _ terms)|exact IHwalk].
  - apply aw_def. exact IHwalk.
Qed.

Section ArgsWalkInstances.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context {c : kername} {decl : global_decl} {u v : Instance.t}
        (look : lookup_env Σ.1 c = Some decl)
        (cu : consistent_instance_ext Σ (universes_decl_of_decl decl) u)
        (cv : consistent_instance_ext Σ (universes_decl_of_decl decl) v)
        (hcmp : cmp_universe_instance (compare_universe Σ Conv) u v)
        {Γ : context} (wfΓ : wf_local Σ Γ).

(** A copy of [ctx_inst_instances_aux] that keeps, at each assumption, the
    conversion of the two declared types it computes. *)
Lemma args_walk_instances_aux (tel : context) :
  forall (Δ : context) (s s' args args' : list term),
    wf_local (Σ.1, universes_decl_of_decl decl) (Δ ,,, List.rev tel) ->
    conv_subslet2 (Σ := Σ) Γ s s' Δ@[u] Δ@[v] ->
    cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args'
      (subst_telescope s 0 tel@[u]) ->
    args_walk Σ Γ args args' (subst_telescope s 0 tel@[u])
      (subst_telescope s' 0 tel@[v]).
Proof using All.
  induction tel as [|d tel0 ih];
    intros Δ s s' args args' hwd hsub hc.
  - cbn in hc |- *. depelim hc. constructor.
  - (* the declared context, split at the declaration being consumed *)
    assert (hwd' : wf_local (Σ.1, universes_decl_of_decl decl)
              ((Δ ,, d) ,,, List.rev tel0)).
    { cbn in hwd. rw -app_assoc in hwd. exact hwd. }
    pose proof (hwΔd := (All_local_env_app_inv hwd').1).
    destruct (All_local_env_tip hwΔd) as [hwΔ hjd].
    (* the two instantiations of the consumed part *)
    destruct (ctx_instances_cc look hwΔ cu cv hcmp wfΓ) as [wu ccu].
    destruct (ctx_instances_cc look hwΔ cv cu ltac:(now symmetry) wfΓ)
      as [wv ccv].
    pose proof (hcl := wf_local_closed_context wfΓ).
    pose proof (hsl := conv_subslet2_left hsub).
    pose proof (hsr := conv_subslet2_right hsub).
    rw subst_instance_context_cons subst_telescope_cons in hc.
    rw !subst_instance_context_cons.
    rw !subst_telescope_cons.
    destruct d as [na [b|] ty sd]; cbn in hjd |- *; cbn in hc.
    + (* a let: it consumes no argument and contributes its own body *)
      destruct hjd as [hb (s0 & hty & es & rel)]. cbn in hb, hty, es. subst s0.
      depelim hc.
      assert (cty : cumulSpec0 typing Σ Γ Conv (subst0 s ty@[u])
                      (subst0 s' ty@[v]) (subst0 s (tSort sd@[u]))).
      { eapply cumul_Trans; [exact hcl| |].
        - exact (subst_instance_conv_decl look hty cu cv hcmp wfΓ hsl).
        - exact (typing_subst_congr_list2 wfΓ wv ccv hsub
                   (decl_type_at_left look hty cu cv hcmp wfΓ)). }
      assert (cbd : cumulSpec0 typing Σ Γ Conv (subst0 s b@[u])
                      (subst0 s' b@[v]) (subst0 s ty@[u])).
      { eapply cumul_Trans; [exact hcl| |].
        - exact (subst_instance_conv_decl look hb cu cv hcmp wfΓ hsl).
        - exact (typing_subst_congr_list2 wfΓ wv ccv hsub
                   (decl_term_at_left look hb hty cu cv hcmp wfΓ)). }
      assert (hbu : Σ ;;; Γ |- subst0 s b@[u] : subst0 s ty@[u])
        by exact (substitution (Δ := []) hsl (conv_boundary_decl_typing look hb cu wfΓ)).
      assert (hbv : Σ ;;; Γ |- subst0 s' b@[v] : subst0 s' ty@[v])
        by exact (substitution (Δ := []) hsr (conv_boundary_decl_typing look hb cv wfΓ)).
      assert (hsub' : conv_subslet2 (Σ := Σ) Γ
                (subst0 s b@[u] :: s) (subst0 s' b@[v] :: s')
                ((Δ ,, vdef na sd b ty)@[u]) ((Δ ,, vdef na sd b ty)@[v])).
      { rw !subst_instance_context_cons. cbn.
        exact (conv_subslet2_def Γ _ _ _ _ na na _ _ _ _ _ _ hsub hbu hbv cbd). }
      rw -(subst_app_telescope [subst0 s b@[u]] s 0 tel0@[u]) in hc.
      pose proof (ih (Δ ,, vdef na sd b ty) _ _ args args' hwd' hsub' hc) as walk.
      apply aw_def.
      rw -(subst_app_telescope [subst0 s b@[u]] s 0 tel0@[u])
        -(subst_app_telescope [subst0 s' b@[v]] s' 0 tel0@[v]).
      exact walk.
    + (* an assumption: each side keeps its own argument, retyped *)
      destruct hjd as [_ (s0 & hty & es & rel)]. cbn in hty, es. subst s0.
      depelim hc. destruct t0 as [ca [ha ha']].
      cbn in ca, ha, ha'.
      assert (cty : cumulSpec0 typing Σ Γ Conv (subst0 s ty@[u])
                      (subst0 s' ty@[v]) (subst0 s (tSort sd@[u]))).
      { eapply cumul_Trans; [exact hcl| |].
        - exact (subst_instance_conv_decl look hty cu cv hcmp wfΓ hsl).
        - exact (typing_subst_congr_list2 wfΓ wv ccv hsub
                   (decl_type_at_left look hty cu cv hcmp wfΓ)). }
      cbn in cty.
      assert (htyv' : Σ ;;; Γ |- subst0 s' ty@[v] : tSort sd@[u]).
      { eapply type_Cumul with (A := tSort sd@[v]) (s := Sort.super sd@[u]).
        - pose proof (h := substitution (Δ := []) hsr
                             (conv_boundary_decl_typing look hty cv wfΓ)).
          cbn in h. exact h.
        - apply type_Sort; [exact wfΓ|exact (wfsort_decl look hty cu)].
        - apply cumul_Sort;
            [exact wfΓ|exact (wfsort_decl look hty cv)
            |exact (wfsort_decl look hty cu)|].
          apply compare_sort_subrel. symmetry. exact (sort_decl hcmp). }
      assert (hiv : Σ ;;; Γ |- i' : subst0 s' ty@[v]).
      { eapply type_Cumul; [exact ha'|exact htyv'|exact cty]. }
      assert (hsub' : conv_subslet2 (Σ := Σ) Γ (i :: s) (i' :: s')
                ((Δ ,, vass na sd ty)@[u]) ((Δ ,, vass na sd ty)@[v])).
      { rw !subst_instance_context_cons. cbn.
        exact (conv_subslet2_ass Γ _ _ _ _ na na _ _ _ _ i i'
                 hsub ha hiv ca). }
      rw -(subst_app_telescope [i] s 0 tel0@[u]) in hc.
      pose proof (ih (Δ ,, vass na sd ty) _ _ inst inst' hwd' hsub' hc) as walk.
      apply aw_ass; [exact (_; cty)|exact (_; ca)|].
      rw -(subst_app_telescope [i] s 0 tel0@[u])
        -(subst_app_telescope [i'] s' 0 tel0@[v]).
      exact walk.
Qed.
(** The same walk when the two argument lists are only known to be typed at
    their own telescopes and pairwise convertible at some type.  At each
    assumption the right argument is retyped at the left declared type, and
    narrowing reads the pair's conversion there (record eta). *)
Lemma args_walk_narrow_aux (hNarrow : ConversionNarrowing Σ) (tel : context) :
  forall (Δ : context) (s s' args args' : list term),
    wf_local (Σ.1, universes_decl_of_decl decl) (Δ ,,, List.rev tel) ->
    conv_subslet2 (Σ := Σ) Γ s s' Δ@[u] Δ@[v] ->
    ctx_inst (typing Σ) Γ args (subst_telescope s 0 tel@[u]) ->
    ctx_inst (typing Σ) Γ args' (subst_telescope s' 0 tel@[v]) ->
    All2 (fun a b => ∑ T, cumulSpec0 typing Σ Γ Conv a b T) args args' ->
    args_walk Σ Γ args args' (subst_telescope s 0 tel@[u])
      (subst_telescope s' 0 tel@[v]).
Proof using All.
  induction tel as [|d tel0 ih];
    intros Δ s s' args args' hwd hsub hl hr pairs.
  - cbn in hl, hr |- *. depelim hl. depelim hr. constructor.
  - assert (hwd' : wf_local (Σ.1, universes_decl_of_decl decl)
              ((Δ ,, d) ,,, List.rev tel0)).
    { cbn in hwd. rw -app_assoc in hwd. exact hwd. }
    pose proof (hwΔd := (All_local_env_app_inv hwd').1).
    destruct (All_local_env_tip hwΔd) as [hwΔ hjd].
    destruct (ctx_instances_cc look hwΔ cu cv hcmp wfΓ) as [wu ccu].
    destruct (ctx_instances_cc look hwΔ cv cu ltac:(now symmetry) wfΓ)
      as [wv ccv].
    pose proof (hcl := wf_local_closed_context wfΓ).
    pose proof (hsl := conv_subslet2_left hsub).
    pose proof (hsr := conv_subslet2_right hsub).
    rw subst_instance_context_cons subst_telescope_cons in hl.
    rw subst_instance_context_cons subst_telescope_cons in hr.
    rw !subst_instance_context_cons.
    rw !subst_telescope_cons.
    destruct d as [na [b|] ty sd]; cbn in hjd |- *; cbn in hl, hr.
    + destruct hjd as [hb (s0 & hty & es & rel)]. cbn in hb, hty, es. subst s0.
      depelim hl. depelim hr.
      assert (cbd : cumulSpec0 typing Σ Γ Conv (subst0 s b@[u])
                      (subst0 s' b@[v]) (subst0 s ty@[u])).
      { eapply cumul_Trans; [exact hcl| |].
        - exact (subst_instance_conv_decl look hb cu cv hcmp wfΓ hsl).
        - exact (typing_subst_congr_list2 wfΓ wv ccv hsub
                   (decl_term_at_left look hb hty cu cv hcmp wfΓ)). }
      assert (hbu : Σ ;;; Γ |- subst0 s b@[u] : subst0 s ty@[u])
        by exact (substitution (Δ := []) hsl (conv_boundary_decl_typing look hb cu wfΓ)).
      assert (hbv : Σ ;;; Γ |- subst0 s' b@[v] : subst0 s' ty@[v])
        by exact (substitution (Δ := []) hsr (conv_boundary_decl_typing look hb cv wfΓ)).
      assert (hsub' : conv_subslet2 (Σ := Σ) Γ
                (subst0 s b@[u] :: s) (subst0 s' b@[v] :: s')
                ((Δ ,, vdef na sd b ty)@[u]) ((Δ ,, vdef na sd b ty)@[v])).
      { rw !subst_instance_context_cons. cbn.
        exact (conv_subslet2_def Γ _ _ _ _ na na _ _ _ _ _ _ hsub hbu hbv cbd). }
      rw -(subst_app_telescope [subst0 s b@[u]] s 0 tel0@[u]) in hl.
      rw -(subst_app_telescope [subst0 s' b@[v]] s' 0 tel0@[v]) in hr.
      pose proof (ih (Δ ,, vdef na sd b ty) _ _ args args' hwd' hsub' hl hr pairs) as walk.
      apply aw_def.
      rw -(subst_app_telescope [subst0 s b@[u]] s 0 tel0@[u])
        -(subst_app_telescope [subst0 s' b@[v]] s' 0 tel0@[v]).
      exact walk.
    + destruct hjd as [_ (s0 & hty & es & rel)]. cbn in hty, es. subst s0.
      depelim hl. depelim hr. depelim pairs.
      rename i0 into i', inst0 into inst'.
      match goal with h : typing Σ Γ i _ |- _ => rename h into ha end.
      match goal with h : typing Σ Γ i' _ |- _ => rename h into hiv end.
      match goal with h : ∑ T, cumulSpec0 typing Σ Γ Conv i i' T |- _ =>
        destruct h as [T0 ca0] end.
      cbn in ha, hiv.
      assert (cty : cumulSpec0 typing Σ Γ Conv (subst0 s ty@[u])
                      (subst0 s' ty@[v]) (subst0 s (tSort sd@[u]))).
      { eapply cumul_Trans; [exact hcl| |].
        - exact (subst_instance_conv_decl look hty cu cv hcmp wfΓ hsl).
        - exact (typing_subst_congr_list2 wfΓ wv ccv hsub
                   (decl_type_at_left look hty cu cv hcmp wfΓ)). }
      cbn in cty.
      assert (htyu : Σ ;;; Γ |- subst0 s ty@[u] : tSort sd@[u]).
      { pose proof (h := substitution (Δ := []) hsl
                           (conv_boundary_decl_typing look hty cu wfΓ)).
        cbn in h. exact h. }
      assert (hiu' : Σ ;;; Γ |- i' : subst0 s ty@[u]).
      { eapply type_Cumul;
          [exact hiv|exact htyu|exact (cumul_Sym typing Σ Γ Conv _ _ _ cty)]. }
      pose proof (hNarrow Γ Conv i i' T0 (subst0 s ty@[u]) ca0 ha hiu') as ca.
      assert (hsub' : conv_subslet2 (Σ := Σ) Γ (i :: s) (i' :: s')
                ((Δ ,, vass na sd ty)@[u]) ((Δ ,, vass na sd ty)@[v])).
      { rw !subst_instance_context_cons. cbn.
        exact (conv_subslet2_ass Γ _ _ _ _ na na _ _ _ _ i i'
                 hsub ha hiv ca). }
      rw -(subst_app_telescope [i] s 0 tel0@[u]) in hl.
      rw -(subst_app_telescope [i'] s' 0 tel0@[v]) in hr.
      pose proof (ih (Δ ,, vass na sd ty) _ _ inst inst' hwd' hsub' hl hr pairs) as walk.
      apply aw_ass; [exact (_; cty)|exact (_; ca)|].
      rw -(subst_app_telescope [i] s 0 tel0@[u])
        -(subst_app_telescope [i'] s' 0 tel0@[v]).
      exact walk.
Qed.

Theorem args_walk_narrow_decl (hNarrow : ConversionNarrowing Σ) {Θ args args'} :
  wf_local (Σ.1, universes_decl_of_decl decl) Θ ->
  ctx_inst (typing Σ) Γ args (List.rev Θ@[u]) ->
  ctx_inst (typing Σ) Γ args' (List.rev Θ@[v]) ->
  All2 (fun a b => ∑ T, cumulSpec0 typing Σ Γ Conv a b T) args args' ->
  args_walk Σ Γ args args' (List.rev Θ@[u]) (List.rev Θ@[v]).
Proof using All.
  intros hw hl hr pairs.
  pose proof (h := args_walk_narrow_aux hNarrow (List.rev Θ) [] [] [] args args').
  rw !subst_telescope_empty -!rev_subst_instance !List.rev_involutive in h.
  cbn in h. rw !app_context_nil_l in h.
  exact (h hw (conv_subslet2_nil Γ) hl hr pairs).
Qed.

Theorem args_walk_instances_decl {Θ args args'} :
  wf_local (Σ.1, universes_decl_of_decl decl) Θ ->
  cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args' (List.rev Θ@[u]) ->
  args_walk Σ Γ args args' (List.rev Θ@[u]) (List.rev Θ@[v]).
Proof using All.
  intros hw hc.
  pose proof (h := args_walk_instances_aux (List.rev Θ) [] [] [] args args').
  rw !subst_telescope_empty -!rev_subst_instance !List.rev_involutive in h.
  cbn in h. rw !app_context_nil_l in h.
  exact (h hw (conv_subslet2_nil Γ) hc).
Qed.

End ArgsWalkInstances.

(** Inversions of an argument derivation at the head of its telescope. *)
Definition normal_args_tel_property {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (j : normalization_judgment) : Type :=
  match j with
  | nj_args Γ args Ξ n =>
      (forall na s b A Θ, Ξ = vdef na s b A :: Θ ->
        deep_args Σ Γ args (subst_telescope [b] 0 Θ) n) ×
      (forall na s A Θ a rest, Ξ = vass na s A :: Θ -> args = a :: rest ->
        ∑ na' nrest nA, n = nfCons na' nrest ×
          deep_type Σ Γ A nA s × deep_normal Σ Γ a na' A nA s ×
          deep_args Σ Γ rest (subst_telescope [a] 0 Θ) nrest)
  | _ => unit
  end.

Lemma normal_derivation_args_tel {cf : checker_flags} {gc : GuardChecker} Σ j
    (h : certified_derivation Σ j) : normal_args_tel_property Σ j.
Proof.
  induction h; cbn [normal_args_tel_property] in *; try exact tt.
  - split; intros; discriminate.
  - split.
    + intros. discriminate.
    + intros na0 s0 A0 Θ a0 rest e e'. noconf e. noconf e'.
      exists na', nargs, nA. exact (eq_refl, (h1, (h2, h3))).
  - split.
    + intros na0 s0 b0 A0 Θ e. noconf e. exact h.
    + intros. discriminate.
Qed.

Section RecursiveComparison.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

(** Context conversion follows from the declaration conversions; equality
    of the normalized declaration types is not needed to build this bridge. *)
Theorem declarative_mfix_context_bridge {Γ Δ defs defs'} :
  normal_ctx_bridge Σ Γ Δ ->
  wf_local Σ (Γ ,,, fix_context defs) ->
  wf_local Σ (Δ ,,, fix_context defs') ->
  cumul_mfixpoint (fun Ξ t u A => cumulSpec0 typing Σ Ξ Conv t u A)
    (compare_sort Σ Conv) Γ defs defs' ->
  normal_ctx_bridge Σ (Γ ,,, fix_context defs) (Δ ,,, fix_context defs').
Proof.
  intros bridge wfLeft wfRight agreement.
  eapply normal_ctx_bridge_fix_context;
    [exact wfΣ|exact bridge|exact wfLeft|exact wfRight|].
  eapply All2_impl; [exact agreement|].
  intros d d' [types [bodies [args [names sorts]]]].
  split; [exact types|]. split; [exact names|].
  now apply normal_sort_eqb_spec.
Qed.

(** Matching entries of convertible blocks have convertible declared
    types; this is the base case of the spine comparisons. *)
Lemma mfix_declared_types_conv {Γ defs defs' idx d d'} :
  cumul_mfixpoint (fun Ξ t u T => cumulSpec0 typing Σ Ξ Conv t u T)
    (compare_sort Σ Conv) Γ defs defs' ->
  nth_error defs idx = Some d -> nth_error defs' idx = Some d' ->
  ∑ S, cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort S).
Proof.
  intros blocks e e'. exact (_; (All2_nth_error idx d d' blocks e e').1).
Qed.

Theorem spine_declarative_comparison_step (injective : Property1 Σ)
    {k Γ Δ args args' h g T U n m V W} :
  type_comparison_below Σ k -> term_comparison_below Σ k ->
  normal_ctx_bridge Σ Γ Δ ->
  All2 (spine_entry_declarative_agreement Σ Γ) args args' ->
  (∑ S, cumulSpec0 typing Σ Γ Conv T U (tSort S)) ->
  deep_spine Σ Γ h T args n V -> deep_spine Σ Δ g U args' m W ->
  nf_size n <= k -> normal_form_eqb Σ n m = true.
Proof.
  intros typesComplete termsComplete bridge agreement.
  induction agreement in h, g, T, U, n, m, V, W |- *;
    intros [S types] left right smaller.
  - unfold deep_spine in left, right. depelim left. depelim right.
    apply normal_form_eqb_refl.
  - destruct r as [names [domSort [codSort [domains [codomains arguments]]]]].
    unfold deep_spine in left, right. depelim left. depelim right.
    destruct (normal_derivation_atom_sound wfΣ _ left4) as [_ reducedLeft].
    destruct (normal_derivation_atom_sound wfΣ _ right4) as [_ reducedRight].
    destruct (cumul_typing wfΣ _ _ _ _ _ types) as [typedT typedU].
    pose proof (reducedLeft _ typedT) as leftProduct.
    pose proof (normal_ctx_bridge_cumul wfΣ bridge
      (reducedRight _ (normal_ctx_bridge_typing_rev wfΣ bridge (typing_wf_local t1) typedU)))
      as rightProduct.
    pose proof (typing_closed_context (wfΣ := wfΣ) t) as closed.
    assert (products : cumulSpec0 typing Σ Γ Conv
      (tProd na' sA' sB' A' B') (tProd na'0 sA'0 sB'0 A'0 B'0) (tSort S)).
    { eapply cumul_Trans; [exact closed|eapply cumul_Sym; exact leftProduct|].
      eapply cumul_Trans; [exact closed|exact types|exact rightProduct]. }
    pose proof (typesComplete (nfProd r0 sA0 sB0 nA0 nB0) ltac:(cbn [nf_size] in smaller |- *; lia) Γ Δ _ _ _ _ _ _
      bridge left5 right5 products) as eProd.
    destruct (cumul_typing wfΣ _ _ _ _ _ products) as [typedP typedP'].
    destruct (deep_product_agreement (injective Γ Conv _ _ S S S
      (dn_whnf_prod Σ Γ _ _ _ _ _) (dn_whnf_prod Σ Γ _ _ _ _ _) typedP typedP' products))
      as [_ [_ [_ [_ [_ [_ [codLeft [codRight codConv]]]]]]]].
    pose proof (conv_read_at_conv_type wfΣ arguments
      (cumul_Sym typing Σ Γ Conv _ _ _ c1)) as argumentsAtA.
    destruct (cumul_typing wfΣ _ _ _ _ _ argumentsAtA) as [argLeft argRight].
    assert (substituted : cumulSpec0 typing Σ Γ Conv
      (B' {0 := aa_arg x}) (B'0 {0 := aa_arg x}) (tSort sB')).
    { assert (slet : subslet Σ Γ [aa_arg x] [vass na' sA' A']).
      { apply (cons_let_ass Σ Γ [] [] na' sA' (aa_arg x) A' (emptyslet Σ Γ)).
        now rw subst_empty. }
      exact (substitution_cumulSpec0 (wfΣ := wfΣ) (Γ := Γ) (Γ' := [vass na' sA' A']) (Δ := [])
        slet (typing_wf_local codLeft) codConv). }
    pose proof (conv_subst0 (wfΣ := wfΣ) codRight argLeft argRight argumentsAtA) as moved.
    assert (next : cumulSpec0 typing Σ Γ Conv
      (B' {0 := aa_arg x}) (B'0 {0 := aa_arg y}) (tSort sB')).
    { eapply cumul_Trans; [exact closed|exact substituted|exact moved]. }
    assert (earg : normal_form_eqb Σ narg narg0 = true).
    { eapply termsComplete;
        [cbn [nf_size] in smaller; lia|exact bridge|exact left3|exact right3|exact arguments
        |exact (_; domains)]. }
    pose proof (IHagreement _ _ _ _ _ _ _ _ (sB'; next) left8 right8
      ltac:(cbn [nf_size] in smaller; lia)) as erest.
    cbn [normal_form_eqb] in eProd |- *.
    rw earg erest. rewrite !andb_true_r. exact eProd.
Qed.

(** The list walk keeps the same recursive contexts while taking the tail.
    Each declaration type and body is strictly smaller than the block form. *)
Theorem mfix_declarative_comparison_step {k Γ Δ defs defs' n m} :
  type_comparison_below Σ k -> term_comparison_below Σ k ->
  normal_ctx_bridge Σ Γ Δ ->
  wf_local Σ (Γ ,,, fix_context defs) ->
  wf_local Σ (Δ ,,, fix_context defs') ->
  cumul_mfixpoint (fun Ξ t u A => cumulSpec0 typing Σ Ξ Conv t u A)
    (compare_sort Σ Conv) Γ defs defs' ->
  deep_mfix Σ Γ (fix_context defs) defs n ->
  deep_mfix Σ Δ (fix_context defs') defs' m ->
  nf_size n <= k -> normal_form_eqb Σ n m = true.
Proof.
  intros typesComplete termsComplete bridge wfLeft wfRight agreement.
  pose proof (declarative_mfix_context_bridge bridge wfLeft wfRight agreement) as extended.
  change (All2 (fun d d' =>
    cumulSpec0 typing Σ Γ Conv (dtype d) (dtype d') (tSort (dsort d)) ×
    cumulSpec0 typing Σ (Γ ,,, fix_context defs) Conv (dbody d) (dbody d')
      (lift0 #|fix_context defs| (dtype d)) ×
    rarg d = rarg d' × eq_binder_annot (dname d) (dname d') ×
    compare_sort Σ Conv (dsort d) (dsort d')) defs defs') in agreement.
  assert (lengths : #|fix_context defs| = #|fix_context defs'|).
  { rw !fix_context_length. exact (All2_length agreement). }
  generalize (fix_context defs) (fix_context defs') lengths extended agreement.
  clear agreement extended wfLeft wfRight lengths.
  intros Ξ Ξ' lengths extended entries.
  induction entries in n, m |- *; intros left right smaller.
  - unfold deep_mfix in left, right. depelim left. depelim right.
    apply normal_form_eqb_refl.
  - destruct r as [types [bodies [args [names sorts]]]].
    unfold deep_mfix in left, right. depelim left. depelim right.
    assert (ety : normal_form_eqb Σ nty nty0 = true).
    { eapply typesComplete;
        [cbn [nf_size] in smaller; lia|exact bridge|exact left1|exact right1|exact types]. }
    assert (ebody : normal_form_eqb Σ nb nb0 = true).
    { eapply termsComplete;
        [cbn [nf_size] in smaller; lia|exact extended|exact left2|exact right2|exact bodies|].
      (* the declared types, weakened under the recursive context *)
      pose proof (typing_wf_local
        (deep_normal_soundness Σ (wfΣ := wfΣ) _ _ _ _ _ _ left2)) as wfΞ.
      rw -lengths. exists (dsort x).
      exact (weakening_cumulSpec0 (wfΣ := wfΣ) (Γ := Γ) (Γ' := []) (Γ'' := Ξ)
        wfΞ (typing_closed_context (cumul_typing wfΣ _ _ _ _ _ types).1) types). }
    pose proof (IHentries _ _ left3 right3
      ltac:(cbn [nf_size] in smaller; lia)) as erest.
    assert (sortsEqual : normal_sort_eqb Σ (dsort x) (dsort y) = true).
    { now apply normal_sort_eqb_spec. }
    cbn [normal_form_eqb]. unfold eq_binder_annot in names.
    now rw args names !eqb_refl sortsEqual ety ebody erest.
Qed.

(** Bare fixpoints expose a block and an empty spine. Their comparison step
    supports converted declaration types, bodies, and stored sorts. *)
Theorem neutral_bare_fix_comparison_step
    {k Γ Δ defs defs' idx n m A B s s'} :
  type_comparison_below Σ k -> term_comparison_below Σ k ->
  normal_ctx_bridge Σ Γ Δ ->
  cumul_mfixpoint (fun Ξ t u T => cumulSpec0 typing Σ Ξ Conv t u T)
    (compare_sort Σ Conv) Γ defs defs' ->
  deep_neutral Σ Γ (tFix defs idx) n A s ->
  deep_neutral Σ Δ (tFix defs' idx) m B s' ->
  nf_size n <= k -> normal_form_eqb Σ n m = true.
Proof.
  intros typesComplete termsComplete bridge agreement left right smaller.
  destruct (normal_derivation_neutral_fix_form _ left defs idx [] eq_refl)
    as (nds & nargs & shape).
  destruct (normal_derivation_neutral_fix_form _ right defs' idx [] eq_refl)
    as (mds & margs & shape').
  subst n m.
  destruct (normal_derivation_neutral_fix_inv wfΣ left)
    as (mf & decl & ar & T & node & declared & retype & wfΓ & guard & types & bodies & check & obligations & block & spine).
  destruct (normal_derivation_neutral_fix_inv wfΣ right)
    as (mf' & decl' & ar' & T' & node' & declared' & retype' & wfΓ' & guard' & types' & bodies' & check' & obligations' & block' & spine').
  change (mkApps (tFix defs idx) [] = mkApps (tFix mf idx) ar) in node.
  change (mkApps (tFix defs' idx) [] = mkApps (tFix mf' idx) ar') in node'.
  apply mkApps_notApp_inj in node as [head arguments]; [|reflexivity|reflexivity].
  apply mkApps_notApp_inj in node' as [head' arguments']; [|reflexivity|reflexivity].
  noconf head. noconf head'. subst ar ar'.
  unfold deep_spine in spine, spine'. depelim spine. depelim spine'.
  pose proof (wf_local_fix_context wfΓ bodies) as wfLeft.
  pose proof (wf_local_fix_context wfΓ' bodies') as wfRight.
  pose proof (mfix_declarative_comparison_step typesComplete termsComplete
    bridge wfLeft wfRight agreement block block'
    ltac:(cbn [nf_size] in smaller; lia)) as blocksEqual.
  cbn [normal_form_eqb]. now rw eqb_refl blocksEqual.
Qed.

Theorem neutral_bare_fix_comparison_from_injectivity
    (injective : DeclarativeNeutralInjectivity Σ)
    {k Γ defs idx u T n m A B s s'} :
  type_comparison_below Σ k -> term_comparison_below Σ k ->
  declarative_positive_type Σ Γ T ->
  whne Σ Γ (tFix defs idx) -> whne Σ Γ u ->
  cumulSpec0 typing Σ Γ Conv (tFix defs idx) u T ->
  deep_neutral Σ Γ (tFix defs idx) n A s ->
  deep_neutral Σ Γ u m B s' ->
  nf_size n <= k -> normal_form_eqb Σ n m = true.
Proof.
  intros typesComplete termsComplete positive neutral neutral' converted left right smaller.
  destruct (declarative_neutral_fix_left
    (declarative_neutral_injectivity injective Γ _ _ _ positive neutral neutral' converted))
    as [defs' [node blocks]]. subst u.
  exact (neutral_bare_fix_comparison_step typesComplete termsComplete
    (normal_ctx_bridge_refl (typing_wf_local (cumul_typing wfΣ _ _ _ _ _ converted).1))
    blocks left right smaller).
Qed.

(** The two argument walks follow their telescopes in step, so each pair of
    arguments is certified at two convertible declared types. *)
Theorem args_declarative_comparison_step {k Γ Δ args args' Ξ Ξ' n m} :
  term_comparison_below Σ k -> normal_ctx_bridge Σ Γ Δ ->
  args_walk Σ Γ args args' Ξ Ξ' ->
  deep_args Σ Γ args Ξ n -> deep_args Σ Δ args' Ξ' m ->
  nf_size n <= k -> normal_form_eqb Σ n m = true.
Proof.
  intros termsComplete bridge walk.
  induction walk in n, m |- *; intros left right smaller.
  - pose proof (deep_args_nil_form Σ Γ [] n left) as ->.
    pose proof (deep_args_nil_form Σ Δ [] m right) as ->.
    apply normal_form_eqb_refl.
  - destruct s0 as [S types]. destruct s1 as [T converted].
    destruct ((normal_derivation_args_tel Σ _ left).2 _ _ _ _ _ _ eq_refl eq_refl)
      as (na0 & nrest & nA & -> & sorted & normal & tail).
    destruct ((normal_derivation_args_tel Σ _ right).2 _ _ _ _ _ _ eq_refl eq_refl)
      as (nb & mrest & mA & -> & sorted' & normal' & tail').
    assert (headEqual : normal_form_eqb Σ na0 nb = true).
    { eapply termsComplete;
        [cbn [nf_size] in smaller; lia|exact bridge|exact normal|exact normal'
        |exact converted|exact (S; types)]. }
    pose proof (IHwalk _ _ tail tail'
      ltac:(cbn [nf_size] in smaller; lia)) as restEqual.
    cbn [normal_form_eqb]. now rw headEqual restEqual.
  - exact (IHwalk _ _ ((normal_derivation_args_tel Σ _ left).1 _ _ _ _ _ eq_refl)
      ((normal_derivation_args_tel Σ _ right).1 _ _ _ _ _ eq_refl) smaller).
Qed.

Lemma declared_inductive_same {i md id md' id'} :
  declared_inductive Σ i md id -> declared_inductive Σ i md' id' ->
  md = md' /\ id = id'.
Proof.
  intros l r.
  unshelve eapply declared_inductive_to_gen in l; tea.
  unshelve eapply declared_inductive_to_gen in r; tea.
  destruct (declared_inductive_inj l r). split; congruence.
Qed.

(** The walk of two inductive argument lists, at two related instances. *)
Lemma ind_args_walk {Γ i mdecl idecl u u' args args'} :
  wf_local Σ Γ -> declared_inductive Σ i mdecl idecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  cumul_ctx_inst (fun Ξ t v A => cumulSpec0 typing Σ Ξ Conv t v A)
    Γ args args' (List.rev (ind_telescope mdecl idecl u)) ->
  args_walk Σ Γ args args' (List.rev (ind_telescope mdecl idecl u))
    (List.rev (ind_telescope mdecl idecl u')).
Proof.
  intros wfΓ hd cu cu' hcmp hc. unfold ind_telescope in *.
  eapply (args_walk_instances_decl (wfΣ := wfΣ)
    (PCUICConversionBoundary.conv_boundary_ind_lookup hd) cu cu' hcmp wfΓ
    (PCUICConversionBoundary.conv_boundary_ind_telescope_decl hd)).
  eapply cumul_ctx_inst_impl; [exact hc|].
  intros t v A conv. destruct (cumul_typing wfΣ _ _ _ _ _ conv) as [ht hv].
  exact (conv, (ht, hv)).
Qed.

(** Parameter lists walk the parameter telescope at both instances. *)
Lemma params_args_walk {Γ i mdecl idecl u u' args args'} :
  wf_local Σ Γ -> declared_inductive Σ i mdecl idecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  cumul_ctx_inst (fun Ξ t v A => cumulSpec0 typing Σ Ξ Conv t v A)
    Γ args args' (List.rev (subst_instance u (ind_params mdecl : context))) ->
  args_walk Σ Γ args args' (List.rev (subst_instance u (ind_params mdecl : context)))
    (List.rev (subst_instance u' (ind_params mdecl : context))).
Proof.
  intros wfΓ hd cu cu' hcmp hc.
  eapply (args_walk_instances_decl (wfΣ := wfΣ)
    (PCUICConversionBoundary.conv_boundary_ind_lookup hd) cu cu' hcmp wfΓ
    (All_local_env_app_inv (PCUICConversionBoundary.conv_boundary_ind_telescope_decl hd)).1).
  eapply cumul_ctx_inst_impl; [exact hc|].
  intros t v A conv. destruct (cumul_typing wfΣ _ _ _ _ _ conv) as [ht hv].
  exact (conv, (ht, hv)).
Qed.

(** The inductive-type step allows arbitrary argument forms and an
    unrestricted target form. Constructor agreement recovers the target
    head; the argument comparisons use the smaller-form hypothesis. *)
Theorem type_ind_declarative_comparison_step
    (injective : Property1 Σ) {k Γ Δ A B i u nargs m S S' R} :
  term_comparison_below Σ k -> normal_ctx_bridge Σ Γ Δ ->
  deep_type Σ Γ A (nfInd i (normal_instance u) nargs) S ->
  deep_type Σ Δ B m S' ->
  cumulSpec0 typing Σ Γ Conv A B (tSort R) ->
  nf_size (nfInd i (normal_instance u) nargs) <= k ->
  normal_form_eqb Σ (nfInd i (normal_instance u) nargs) m = true.
Proof.
  intros termsComplete bridge left right converted smaller.
  destruct (deep_type_reduction_certificate Σ Γ A _ S left)
    as [A0 [redLeft headLeft]].
  destruct (deep_type_reduction_certificate Σ Δ B _ S' right)
    as [B0 [redRight headRight]].
  pose proof (deep_type_reduct_conversion wfΣ bridge redLeft redRight converted) as headConv.
  pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ right)) as wfΔ.
  destruct (deep_type_whnf_ind_inv _ _ _ _ _ _ headLeft)
    as (u0 & args & md & id & node & instance & declared & sorted & sortEq & arguments).
  pose proof (normal_instance_injective _ _ (eq_sym instance)) as sameInstance.
  subst u0 A0.
  pose proof (injective Δ Conv _ B0 S S' R
    (dn_whnf_ind Σ Δ i u args) (deep_type_red_whnf redRight)
    (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ sorted)
    (normal_derivation_type_sorting Σ _ headRight)
    (normal_ctx_bridge_cumul_reverse wfΣ bridge wfΔ headConv)) as agreement.
  destruct (deep_ind_agreement_left agreement)
    as (u' & args' & md' & id' & node' & declared' & inst & inst' & instances & convertedArgs).
  subst B0.
  destruct (deep_type_whnf_ind_parts headRight)
    as (margs & md0 & id0 & shape & argumentForms).
  subst m.
  destruct (declared_inductive_same declared declared') as [<- <-].
  destruct (deep_type_whnf_ind_inv _ _ _ _ _ _ headRight)
    as (u1 & args1 & md1 & id1 & node1 & _ & declared1 & _ & _ & argumentForms1).
  noconf node1.
  destruct (declared_inductive_same declared declared1) as [<- <-].
  clear argumentForms. rename argumentForms1 into argumentForms.
  pose proof (args_walk_impl (ind_args_walk wfΔ declared inst inst' instances convertedArgs)
    (fun t v T comparison => normal_ctx_bridge_cumul wfΣ bridge comparison)) as walk.
  pose proof (args_declarative_comparison_step termsComplete bridge walk
    arguments argumentForms ltac:(cbn [nf_size] in smaller; lia)) as argsEqual.
  cbn [normal_form_eqb]. rw eqb_refl argsEqual andb_true_r.
  now apply normal_instance_eqb_spec.
Qed.

Theorem type_product_declarative_comparison_step
    (injective : Property1 Σ) {k Γ Δ A B r sa sb nA nB m S S' R} :
  type_comparison_below Σ k -> normal_ctx_bridge Σ Γ Δ ->
  deep_type Σ Γ A (nfProd r sa sb nA nB) S ->
  deep_type Σ Δ B m S' ->
  cumulSpec0 typing Σ Γ Conv A B (tSort R) ->
  nf_size (nfProd r sa sb nA nB) <= k ->
  normal_form_eqb Σ (nfProd r sa sb nA nB) m = true.
Proof.
  intros typesComplete bridge left right converted smaller.
  destruct (deep_type_reduction_certificate Σ Γ A _ S left)
    as [A0 [redLeft headLeft]].
  destruct (deep_type_reduction_certificate Σ Δ B _ S' right)
    as [B0 [redRight headRight]].
  pose proof (deep_type_reduct_conversion wfΣ bridge redLeft redRight converted) as headConv.
  pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ right)) as wfΔ.
  destruct (deep_type_whnf_product_inv _ _ _ _ _ _ _ _ headLeft)
    as (na & X & Y & node & rel & sorted & sortEq & domain & codomain).
  subst A0.
  pose proof (injective Δ Conv _ B0 S S' R
    (dn_whnf_prod Σ Δ na sa sb X Y) (deep_type_red_whnf redRight)
    (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ sorted)
    (normal_derivation_type_sorting Σ _ headRight)
    (normal_ctx_bridge_cumul_reverse wfΣ bridge wfΔ headConv)) as agreementΔ.
  destruct (deep_product_agreement_left agreementΔ)
    as (na' & sa' & sb' & X' & Y' & node' & rest).
  subst B0.
  pose proof (injective Γ Conv _ _ S S' R
    (dn_whnf_prod Σ Γ na sa sb X Y) (dn_whnf_prod Σ Γ na' sa' sb' X' Y')
    sorted (normal_ctx_bridge_typing wfΣ bridge
      (normal_derivation_type_sorting Σ _ headRight)) headConv) as agreement.
  destruct (deep_type_whnf_product_parts headRight)
    as (mA & mB & shape & domain' & codomain').
  subst m.
  destruct (deep_product_agreement agreement)
    as [binders [domainSort [domainWf [codomainSort [codomainWf [domains codomains]]]]]].
  assert (equalDomainSort : normal_sort_eqb Σ sa sa' = true).
  { now apply normal_sort_eqb_spec. }
  assert (equalCodomainSort : normal_sort_eqb Σ sb sb' = true).
  { now apply normal_sort_eqb_spec. }
  assert (equalBinder : (r == na'.(binder_relevance)) = true).
  { rw -rel. unfold eq_binder_annot in binders. now rw binders eqb_refl. }
  assert (domainEqual : normal_form_eqb Σ nA mA = true).
  { eapply typesComplete;
      [cbn [nf_size] in smaller; lia|exact bridge|exact domain|exact domain'|exact (sconv_conv domains)]. }
  pose proof (normal_ctx_bridge_vass wfΣ bridge
    (typing_wf_local (deep_type_has_type Σ _ _ _ _ codomain))
    (typing_wf_local (deep_type_has_type Σ _ _ _ _ codomain'))
    binders (sconv_conv domains) equalDomainSort) as extended.
  assert (codomainEqual : normal_form_eqb Σ nB mB = true).
  { eapply typesComplete;
      [cbn [nf_size] in smaller; lia|exact extended|exact codomain|exact codomain'|exact (sconv_conv codomains)]. }
  cbn [normal_form_eqb].
  now rw equalBinder equalDomainSort equalCodomainSort domainEqual codomainEqual.
Qed.

(** Proof erasure needs a comparison of the propositions, which are stored
    inside the proof form and therefore strictly smaller. The target form
    and both assigned types are unrestricted. *)
Theorem proof_declarative_comparison_step
    (normalizes : DeepNormalizationIn Σ) (injective : Property1 Σ)
    {k Γ Δ t u A B n m nA mA s s' T} :
  type_comparison_below Σ k -> normal_ctx_bridge Σ Γ Δ ->
  Sort.is_sprop s = true ->
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Δ u m B mA s' ->
  cumulSpec0 typing Σ Γ Conv t u T ->
  nf_size n <= k -> normal_form_eqb Σ n m = true.
Proof.
  intros typesComplete bridge proofSort left right converted smaller.
  assert (isSProp : s = sSProp) by (destruct s; cbn in proofSort; congruence).
  subst s.
  pose proof (deep_normal_boundary Σ _ _ _ _ _ _ left) as leftType.
  pose proof (deep_normal_boundary Σ _ _ _ _ _ _ right) as rightType.
  pose proof (deep_normal_soundness Σ (wfΣ := wfΣ) _ _ _ _ _ _ left) as typed.
  pose proof (normal_ctx_bridge_typing wfΣ bridge
    (deep_normal_soundness Σ (wfΣ := wfΣ) _ _ _ _ _ _ right)) as typed'.
  pose proof (deep_type_has_type Σ _ _ _ _ leftType) as sortedA.
  pose proof (sprop_types_conv wfΣ normalizes injective typed
    (cumul_typing wfΣ _ _ _ _ _ converted).1 sortedA) as typesAT.
  pose proof (conv_read_at_conv_type wfΣ converted
    (cumul_Sym typing Σ Γ Conv _ _ _ typesAT)) as convertedAtA.
  pose proof (sprop_types_conv wfΣ normalizes injective
    (cumul_typing wfΣ _ _ _ _ _ convertedAtA).2 typed' sortedA) as typesAB.
  pose proof (sprop_typed_sort wfΣ normalizes injective
    (cumul_typing wfΣ _ _ _ _ _ typesAB).2
    (normal_ctx_bridge_typing wfΣ bridge
      (deep_type_has_type Σ _ _ _ _ rightType))) as isSProp'.
  subst s'.
  pose proof (deep_normal_prop_form left eq_refl) as shape.
  rw shape in smaller.
  rw shape (deep_normal_prop_form right eq_refl).
  cbn [normal_form_eqb].
  eapply typesComplete;
    [cbn [nf_size] in smaller; lia|exact bridge|exact leftType|exact rightType|].
  exact typesAB.
Qed.

Lemma eta_application_head_conversion {Γ na sa sb Dom Cod f g} :
  typing Σ (Γ ,, vass na sa Dom) Cod (tSort sb) ->
  cumulSpec0 typing Σ Γ Conv f g (tProd na sa sb Dom Cod) ->
  cumulSpec0 typing Σ (Γ ,, vass na sa Dom) Conv
    (tApp na sa sb (lift0 1 Dom) (lift 1 1 Cod) (lift0 1 f) (tRel 0))
    (tApp na sa sb (lift0 1 Dom) (lift 1 1 Cod) (lift0 1 g) (tRel 0)) Cod.
Proof.
  intros tCod heads.
  pose proof (typing_wf_local tCod) as hw.
  pose proof (weakening_typing (wfΣ := wfΣ)
    (Γ := Γ) (Γ' := [vass na sa Dom])
    (Γ'' := [vass na sa Dom]) hw tCod) as tCodLift.
  cbn in tCodLift.
  pose proof (All_local_env_tip (typing_wf_local tCodLift)).2 as hjLift.
  pose proof (type_Rel Σ _ 0 (vass na sa Dom) hw eq_refl) as hRel.
  cbn in hRel.
  pose proof (weakening_cumulSpec0_0 (wfΣ := wfΣ)
    (Γ' := [vass na sa Dom]) hw
    (typing_closed_context (cumul_typing wfΣ _ _ _ _ _ heads).1) heads) as headsLift.
  cbn in headsLift.
  assert (eCod : (lift 1 1 Cod){0 := tRel 0} = Cod).
  { unfold subst1. change 1 with (Datatypes.S 0) at 2.
    rw (subst_reli_lift_id 0 0 Cod (le_n 0)). apply lift0_id. }
  replace Cod with ((lift 1 1 Cod){0 := tRel 0}) at 3 by now rw eCod.
  eapply cumul_App;
    [reflexivity|reflexivity| |reflexivity| |exact hjLift|
     exact (cumul_Refl typing Σ _ Conv _ _ (unlift_TypUniv hjLift))|
     exact (cumul_Refl typing Σ _ Conv _ _ tCodLift)|exact headsLift|
     exact (cumul_Refl typing Σ _ Conv _ _ hRel)].
  - exact (typing_wf_sort wfΣ (unlift_TypUniv hjLift)).
  - exact (typing_wf_sort wfΣ tCod).
Qed.

(** Function forms compare domains, codomains, and eta-expanded bodies.
    Both body certificates remain in their own converted binder contexts. *)
Theorem lambda_whnf_declarative_comparison_step
    (hNarrow : ConversionNarrowing Σ) (injective : Property1 Σ)
    {k Γ Δ f g TL TR nTL nTR S S' r r' sa sb sa' sb' nD nC nf mD mC mf T} :
  type_comparison_below Σ k -> term_comparison_below Σ k ->
  normal_ctx_bridge Σ Γ Δ ->
  deep_normal_whnf Σ Γ f (nfLambda r sa sb nD nC nf) TL nTL S ->
  deep_normal_whnf Σ Δ g (nfLambda r' sa' sb' mD mC mf) TR nTR S' ->
  cumulSpec0 typing Σ Γ Conv f g T ->
  (∑ R, cumulSpec0 typing Σ Γ Conv TL TR (tSort R)) ->
  nf_size (nfLambda r sa sb nD nC nf) <= k ->
  normal_form_eqb Σ (nfLambda r sa sb nD nC nf)
    (nfLambda r' sa' sb' mD mC mf) = true.
Proof.
  intros typesComplete termsComplete bridge left right converted [R productConversion] smaller.
  destruct (deep_normal_whnf_lambda_inv Σ Γ f TL nTL S r sa sb nD nC nf left)
    as (na & Dom & Cod & node & typeForm & rel & typed & sorted & sortEq & domain & codomain & body).
  destruct (deep_normal_whnf_lambda_inv Σ Δ g TR nTR S' r' sa' sb' mD mC mf right)
    as (na' & Dom' & Cod' & node' & typeForm' & rel' & typed' & sorted' & sortEq' & domain' & codomain' & body').
  subst TL TR.
  (* Function eta, completeness side: the comparison is read at the left
     function type, which both endpoints inhabit (narrowing ruling). *)
  assert (rightAtLeft : typing Σ Γ g (tProd na sa sb Dom Cod)).
  { eapply type_Cumul;
      [exact (normal_ctx_bridge_typing wfΣ bridge typed')
      |exact (cumul_typing wfΣ _ _ _ _ _ productConversion).1
      |exact (cumul_of_conv (cumul_Sym typing Σ Γ Conv _ _ _ productConversion))]. }
  pose proof (hNarrow Γ Conv f g T _ converted typed rightAtLeft) as convertedAtProduct.
  pose proof (injective Γ Conv _ _ S S' R
    (dn_whnf_prod Σ Γ na sa sb Dom Cod)
    (dn_whnf_prod Σ Γ na' sa' sb' Dom' Cod') sorted
    (normal_ctx_bridge_typing wfΣ bridge sorted') productConversion) as agreement.
  destruct (deep_product_agreement agreement)
    as [binders [domainSort [domainWf [codomainSort [codomainWf [domains codomains]]]]]].
  assert (equalDomainSort : normal_sort_eqb Σ sa sa' = true).
  { now apply normal_sort_eqb_spec. }
  assert (equalCodomainSort : normal_sort_eqb Σ sb sb' = true).
  { now apply normal_sort_eqb_spec. }
  assert (equalBinder : (r == r') = true).
  { rw -rel -rel'. unfold eq_binder_annot in binders. now rw binders eqb_refl. }
  assert (domainEqual : normal_form_eqb Σ nD mD = true).
  { eapply typesComplete;
      [cbn [nf_size] in smaller; lia|exact bridge|exact domain|exact domain'|exact (sconv_conv domains)]. }
  pose proof (normal_ctx_bridge_vass wfΣ bridge
    (typing_wf_local (deep_type_has_type Σ _ _ _ _ codomain))
    (typing_wf_local (deep_type_has_type Σ _ _ _ _ codomain'))
    binders (sconv_conv domains) equalDomainSort) as extended.
  assert (codomainEqual : normal_form_eqb Σ nC mC = true).
  { eapply typesComplete;
      [cbn [nf_size] in smaller; lia|exact extended|exact codomain|exact codomain'|exact (sconv_conv codomains)]. }
  pose proof (deep_type_has_type Σ _ _ _ _ codomain) as tCod.
  pose proof (eta_application_head_conversion tCod convertedAtProduct) as canonical.
  pose proof (normal_eta_app_component_transport wfΣ Γ na sa sb Dom Dom' Cod Cod' g
    tCod (cumul_typing wfΣ _ _ _ _ _ convertedAtProduct).2
    (sconv_conv domains) (sconv_conv codomains)) as components.
  pose proof (normal_ctx_bridge_typing wfΣ extended
    (deep_normal_soundness Σ (wfΣ := wfΣ) _ _ _ _ _ _ body')) as actualTyping.
  pose proof (normal_eta_app_annotation_alpha wfΣ Γ na na' sa sb sa' sb'
    Dom Dom' Cod Cod' g tCod (sconv_conv codomains) binders
    equalDomainSort equalCodomainSort (cumul_typing wfΣ _ _ _ _ _ components).2
    actualTyping) as annotations.
  assert (bodyConversion : cumulSpec0 typing Σ (Γ ,, vass na sa Dom) Conv
    (tApp na sa sb (lift0 1 Dom) (lift 1 1 Cod) (lift0 1 f) (tRel 0))
    (tApp na' sa' sb' (lift0 1 Dom') (lift 1 1 Cod') (lift0 1 g) (tRel 0)) Cod).
  { eapply cumul_Trans; [exact (typing_closed_context tCod)|exact canonical|].
    eapply cumul_Trans; [exact (typing_closed_context tCod)|exact components|exact annotations]. }
  assert (bodyEqual : normal_form_eqb Σ nf mf = true).
  { eapply termsComplete;
      [cbn [nf_size] in smaller; lia|exact extended|exact body|exact body'|exact bodyConversion
       |exact (_; sconv_conv codomains)]. }
  cbn [normal_form_eqb].
  now rw equalBinder equalDomainSort equalCodomainSort domainEqual codomainEqual bodyEqual.
Qed.

Lemma normal_reduct_conversion {Γ Δ f f' g g' A B s s' T} :
  normal_ctx_bridge Σ Γ Δ ->
  deep_red_term Σ Γ f f' A s -> deep_red_term Σ Δ g g' B s' ->
  cumulSpec0 typing Σ Γ Conv f g T ->
  cumulSpec0 typing Σ Γ Conv f' g' T.
Proof.
  intros bridge left right converted.
  destruct (normal_derivation_atom_sound wfΣ _ left) as [typed leftReduction].
  destruct (normal_derivation_atom_sound wfΣ _ right) as [typed' rightReduction].
  destruct (cumul_typing wfΣ _ _ _ _ _ converted) as [tf tg].
  pose proof (leftReduction T tf) as leftAtT.
  pose proof (normal_ctx_bridge_cumul wfΣ bridge (rightReduction T
    (normal_ctx_bridge_typing_reverse wfΣ bridge (typing_wf_local typed') tg)))
    as rightAtT.
  eapply cumul_Trans;
    [exact (typing_closed_context typed)|now apply cumul_Sym|].
  eapply cumul_Trans;
    [exact (typing_closed_context typed)|exact converted|exact rightAtT].
Qed.

Lemma normal_lambda_relevant_sort {Γ f A nA S r sa sb nD nC nf} :
  deep_normal Σ Γ f (nfLambda r sa sb nD nC nf) A nA S ->
  Sort.is_sprop S = false.
Proof.
  intro cert. unfold deep_normal in cert. depelim cert; try discriminate; assumption.
Qed.

Lemma normal_whnf_product_form {Γ f na sa sb Dom Cod n nT S} :
  deep_normal_whnf Σ Γ f n (tProd na sa sb Dom Cod) nT S ->
  ∑ nD nC nf, n = nfLambda na.(binder_relevance) sa sb nD nC nf.
Proof.
  intro cert. unfold deep_normal_whnf in cert. depelim cert; try contradiction.
  do 3 eexists. reflexivity.
Qed.

(** A function form on the left recovers a function form on the right by
    type injectivity. No shape restriction is imposed on the target. *)
Lemma conv_types_same_proof_sort
    (normalizes : DeepNormalizationIn Σ) (injective : Property1 Σ)
    {Γ Δ A B S S' R} :
  normal_ctx_bridge Σ Γ Δ ->
  typing Σ Γ A (tSort S) -> typing Σ Δ B (tSort S') ->
  cumulSpec0 typing Σ Γ Conv A B (tSort R) ->
  Sort.is_sprop S = Sort.is_sprop S'.
Proof.
  intros bridge hA hB c.
  destruct (cumul_typing wfΣ _ _ _ _ _ c) as [hAR hBR].
  pose proof (sort_class_agreement wfΣ normalizes injective _ _ _ _ hA hAR) as e1.
  pose proof (sort_class_agreement wfΣ normalizes injective _ _ _ _
    (normal_ctx_bridge_typing wfΣ bridge hB) hBR) as e2.
  destruct S, S', R; cbn in e1, e2 |- *; congruence.
Qed.

Lemma reduct_types_conversion
    (normalizes : DeepNormalizationIn Σ) (injective : Property1 Σ)
    {Γ Δ X A B B' a R s'} :
  normal_ctx_bridge Σ Γ Δ ->
  cumulSpec0 typing Σ Γ Conv X A (tSort a) ->
  cumulSpec0 typing Σ Γ Conv A B (tSort R) ->
  deep_red_type Σ Δ B B' s' ->
  ∑ R', cumulSpec0 typing Σ Γ Conv X B' (tSort R').
Proof.
  intros bridge toA sourceTypes reduced.
  destruct (normal_derivation_atom_sound wfΣ _ reduced) as [tB redB].
  destruct (cumul_trans_at_sorts wfΣ normalizes injective toA sourceTypes) as [R1 toB].
  exact (cumul_trans_at_sorts wfΣ normalizes injective toB
    (normal_ctx_bridge_cumul wfΣ bridge (redB _ tB))).
Qed.

Theorem lambda_declarative_comparison_step
    (hNarrow : ConversionNarrowing Σ)
    (normalizes : DeepNormalizationIn Σ) (injective : Property1 Σ)
    {k Γ Δ f g A B nA mA S S' r sa sb nD nC nf m T} :
  type_comparison_below Σ k -> term_comparison_below Σ k ->
  normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ f (nfLambda r sa sb nD nC nf) A nA S ->
  deep_normal Σ Δ g m B mA S' ->
  cumulSpec0 typing Σ Γ Conv f g T ->
  (∑ R, cumulSpec0 typing Σ Γ Conv A B (tSort R)) ->
  nf_size (nfLambda r sa sb nD nC nf) <= k ->
  normal_form_eqb Σ (nfLambda r sa sb nD nC nf) m = true.
Proof.
  intros typesComplete termsComplete bridge left right converted [R sourceTypes] smaller.
  pose proof (deep_normal_boundary Σ _ _ _ _ _ _ left) as leftType.
  pose proof (deep_normal_boundary Σ _ _ _ _ _ _ right) as rightType.
  pose proof (conv_types_same_proof_sort normalizes injective bridge
    (deep_type_has_type Σ _ _ _ _ leftType)
    (deep_type_has_type Σ _ _ _ _ rightType) sourceTypes) as sameProofSort.
  pose proof (normal_lambda_relevant_sort left) as leftRelevant.
  assert (rightRelevant : Sort.is_sprop S' = false).
  { rw -sameProofSort. exact leftRelevant. }
  destruct (deep_normal_reduction_certificate left leftRelevant)
    as (TL & f' & [typeRedLeft redLeft] & headLeft).
  destruct (deep_normal_reduction_certificate right rightRelevant)
    as (TR & g' & [typeRedRight redRight] & headRight).
  pose proof (normal_reduct_conversion bridge redLeft redRight converted) as headConv.
  destruct (normal_derivation_atom_sound wfΣ _ typeRedLeft) as [tA redA].
  destruct (normal_derivation_atom_sound wfΣ _ typeRedRight) as [tB redB].
  destruct (cumul_trans_at_sorts wfΣ normalizes injective
    (cumul_Sym typing Σ Γ Conv _ _ _ (redA _ tA)) sourceTypes) as [R1 leftToB].
  destruct (cumul_trans_at_sorts wfΣ normalizes injective leftToB
    (normal_ctx_bridge_cumul wfΣ bridge (redB _ tB))) as [R2 productConversion].
  destruct (deep_normal_whnf_lambda_inv Σ Γ f' TL nA S
    r sa sb nD nC nf headLeft)
    as (na & Dom & Cod & node & typeForm & rel & typed & sorted & sortEq & domain & codomain & body).
  subst TL.
  pose proof (deep_normal_whnf_boundary Σ _ _ _ _ _ _ headRight) as rightHeadType.
  pose proof (normal_derivation_type_sorting Σ _ rightHeadType) as rightSorted.
  pose proof (typing_wf_local rightSorted) as wfΔ.
  pose proof (injective Δ Conv _ TR S S' R2
    (dn_whnf_prod Σ Δ na sa sb Dom Cod) (deep_type_red_whnf typeRedRight)
    (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ sorted) rightSorted
    (normal_ctx_bridge_cumul_reverse wfΣ bridge wfΔ productConversion)) as agreement.
  destruct (deep_product_agreement_left agreement)
    as (na' & sa' & sb' & Dom' & Cod' & node' & rest).
  subst TR.
  destruct (normal_whnf_product_form headRight) as (mD & mC & mf & shape).
  subst m.
  exact (lambda_whnf_declarative_comparison_step hNarrow injective
    typesComplete termsComplete bridge headLeft headRight headConv (R2; productConversion) smaller).
Qed.

Inductive canonical_type_head : normal_form -> Type :=
| cth_sort R : canonical_type_head (nfSort R)
| cth_product r sa sb nD nC : canonical_type_head (nfProd r sa sb nD nC)
| cth_inductive i u args : canonical_type_head (nfInd i (normal_instance u) args).
Derive Signature for canonical_type_head.

Lemma normal_whnf_canonical_type_sort {Γ t n A nA s} :
  canonical_type_head n -> deep_normal_whnf Σ Γ t n A nA s ->
  ∑ R, A = tSort R.
Proof.
  intros shape cert. destruct shape; unfold deep_normal_whnf in cert;
    depelim cert; try discriminate; try (eexists; reflexivity).
  all: exfalso; match goal with
    H : certified_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (normal_derivation_neutral_nf Σ _ H) as neutral;
      cbn [neutral_nf_property neutral_nf] in neutral; discriminate neutral
  end.
Qed.

Lemma normal_canonical_type_certificate {Γ t n A nA s} :
  canonical_type_head n -> deep_normal Σ Γ t n A nA s ->
  ∑ R, deep_type Σ Γ t n R.
Proof.
  intros shape cert. unfold deep_normal in cert. depelim cert.
  - destruct (normal_whnf_canonical_type_sort shape cert3) as [R node].
    subst A'. exists R. eapply dn_type_red.
    + unfold deep_red_term in cert2. depelim cert2.
      eapply dn_red_type; eassumption.
    + exact (deep_normal_whnf_sort_type wfΣ cert3).
  - depelim shape; discriminate.
Qed.

(** Reading a type-valued normal form as a type avoids comparing it twice.
    The sort, product, and saturated inductive cases then use their own steps. *)
Theorem canonical_type_term_comparison_step
    (normalizes : DeepNormalizationIn Σ) (injective : Property1 Σ)
    {k Γ Δ t u A B n m nA mA s s' T} :
  type_comparison_below Σ k -> term_comparison_below Σ k ->
  canonical_type_head n -> normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Δ u m B mA s' ->
  cumulSpec0 typing Σ Γ Conv t u T ->
  nf_size n <= k -> normal_form_eqb Σ n m = true.
Proof.
  intros typesComplete termsComplete shape bridge left right converted smaller.
  destruct (normal_canonical_type_certificate shape left) as [R leftType].
  destruct (conv_read_at_sort wfΣ normalizes injective converted
    (deep_type_has_type Σ _ _ _ _ leftType)) as [Rc convertedAtSort].
  pose proof (typing_wf_local (deep_normal_soundness Σ (wfΣ := wfΣ) _ _ _ _ _ _ right)) as wfΔ.
  pose proof (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ
    (cumul_typing wfΣ _ _ _ _ _ convertedAtSort).2) as sortedRight.
  destruct (deep_normal_typed_at_sort wfΣ normalizes injective right sortedRight)
    as [R' rightType].
  destruct shape.
  - exact (structural_type_comparison_complete wfΣ injective _ (stf_sort R0)
      _ _ _ _ _ _ _ _ bridge leftType rightType convertedAtSort).
  - exact (type_product_declarative_comparison_step injective typesComplete
      bridge leftType rightType convertedAtSort smaller).
  - exact (type_ind_declarative_comparison_step injective termsComplete
      bridge leftType rightType convertedAtSort smaller).
Qed.

(** Projection congruence compares every field of two record eta expansions,
    with the instance and parameters each expansion actually records. *)
Lemma record_eta_projections_convert
    (normalizes : DeepNormalizationIn Σ) (injective : Property1 Σ)
    {Γ ind md id cd u v params params' t w T} :
  declared_constructor Σ (ind, 0) md id cd -> eta_record id = true ->
  typing Σ Γ t (tInd ind u params) -> typing Σ Γ w (tInd ind v params') ->
  cmp_universe_instance (compare_universe Σ Conv) u v ->
  cumul_ctx_inst (fun Ξ a b A => cumulSpec0 typing Σ Ξ Conv a b A)
    Γ params params' (List.rev md.(ind_params)@[u]) ->
  cumulSpec0 typing Σ Γ Conv t w T ->
  All2 (fun a b => ∑ A, cumulSpec0 typing Σ Γ Conv a b A)
    (PCUICCumulativitySpec.record_projections ind md id u params t)
    (PCUICCumulativitySpec.record_projections ind md id v params' w).
Proof.
  intros declared record left right instances parameters converted.
  destruct (eta_record_inv record) as [cd0 [constructors [noIndices rest]]].
  destruct (annotated_typing_boundary left) as [S sorted].
  destruct (annotated_typing_boundary right) as [S' sorted'].
  pose proof (record_params_length wfΣ (proj1 declared) noIndices sorted) as count.
  pose proof (record_params_length wfΣ (proj1 declared) noIndices sorted') as count'.
  rw (onNpars (on_declared_inductive (proj1 declared)).1) in count, count'.
  pose proof (declared_observer_inductive_walk (proj1 declared) left) as walk.
  pose proof (declared_observer_inductive_walk (proj1 declared) right) as walk'.
  assert (telescope : ind_telescope md id u = md.(ind_params)@[u]).
  { now rw /ind_telescope noIndices /app_context /=. }
  assert (telescope' : ind_telescope md id v = md.(ind_params)@[v]).
  { now rw /ind_telescope noIndices /app_context /=. }
  rw telescope in walk. rw telescope' in walk'.
  pose proof (annotated_scrutinee_instance (proj1 declared) left) as consistent.
  pose proof (annotated_scrutinee_instance (proj1 declared) right) as consistent'.
  pose proof (conv_read_at_ind wfΣ normalizes injective converted left) as scrutinees.
  unfold PCUICCumulativitySpec.record_projections, mapi. apply record_mapi_pairwise.
  apply forall_nth_error_Alli. intros k pd selected. cbn.
  set (p := mkProjection ind md.(ind_npars) k).
  assert (projection : declared_projection Σ p md id cd pd).
  { split; [exact declared|]. split; [exact selected|reflexivity]. }
  pose proof (declared_projection_sorting projection left count walk) as field.
  pose proof (declared_projection_sorting projection right count' walk') as field'.
  exists (subst0 (t :: List.rev params) pd.(proj_type)@[u]).
  eapply cumul_Proj;
    [exact projection|exact (compare_sort_instances_agree pd.(proj_sort) instances)
    |exact (typing_wf_sort wfΣ field')|exact instances|exact consistent|exact consistent'
    |exact count|exact field|exact parameters|exact scrutinees|reflexivity].
Qed.

(** Record eta compares parameters and projections, whose term certificates
    are strict children of the constructor form. No record-value comparison
    is required to compare one of those children. *)
Lemma ctx_inst_typing_transport {Γ Γ' args tel} :
  (forall t T, typing Σ Γ t T -> typing Σ Γ' t T) ->
  ctx_inst (typing Σ) Γ args tel -> ctx_inst (typing Σ) Γ' args tel.
Proof.
  intros h c. induction c; econstructor; eauto.
Qed.

Theorem record_normal_forms_declarative_comparison_step
    (hNarrow : ConversionNarrowing Σ)
    (normalizes : DeepNormalizationIn Σ) (injective : Property1 Σ)
    {bound Γ Δ t w ind u v nargs margs md id cd A B nA mA s s' T} :
  term_comparison_below Σ bound -> normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (ind, 0) md id cd -> eta_record id = true ->
  deep_normal Σ Γ t (nfConstruct ind 0 (normal_instance u) nargs) A nA s ->
  deep_normal Σ Δ w (nfConstruct ind 0 (normal_instance v) margs) B mA s' ->
  cumulSpec0 typing Σ Γ Conv t w T ->
  nf_size (nfConstruct ind 0 (normal_instance u) nargs) <= bound ->
  normal_form_eqb Σ (nfConstruct ind 0 (normal_instance u) nargs)
    (nfConstruct ind 0 (normal_instance v) margs) = true.
Proof.
  intros termsComplete bridge declared record left right converted smaller.
  destruct (deep_normal_record_certificate wfΣ Γ t A nA s ind u nargs md id cd declared record left)
    as (t' & params & mdL & idL & cdL & reduced & declaredL & typed & sorted & arguments).
  destruct (deep_normal_record_certificate wfΣ Δ w B mA s' ind v margs md id cd declared record right)
    as (w' & params' & mdR & idR & cdR & reduced' & declaredR & typed' & sorted' & arguments').
  pose proof declared as dg. pose proof declaredL as dl. pose proof declaredR as dr.
  unshelve eapply declared_constructor_to_gen in dg, dl, dr; tea.
  destruct (declared_constructor_inj dg dl) as [<- [<- <-]].
  destruct (declared_constructor_inj dg dr) as [<- [<- <-]].
  pose proof (normal_reduct_conversion bridge reduced reduced' converted) as headsConverted.
  pose proof (normal_ctx_bridge_typing wfΣ bridge typed') as typedHere.
  pose proof (normal_derivation_type_sorting Σ _ sorted) as sortedLeft.
  pose proof (normal_ctx_bridge_typing wfΣ bridge
    (normal_derivation_type_sorting Σ _ sorted')) as sortedRight.
  pose proof (converted_types_agree wfΣ normalizes injective headsConverted typed typedHere
    sortedLeft sortedRight (dn_whnf_ind Σ Γ ind u params) (dn_whnf_ind Σ Γ ind v params')) as types.
  destruct (deep_ind_agreement_left types)
    as (v0 & params0 & md0 & id0 & node & declaration & consistent & consistent' & instances & parameters).
  noconf node.
  pose proof (proj1 declared) as di. pose proof declaration as di0.
  unshelve eapply declared_inductive_to_gen in di, di0; tea.
  destruct (declared_inductive_inj di di0) as [<- <-].
  destruct (eta_record_inv record) as [cd0 [constructors [noIndices rest]]].
  rw /ind_telescope noIndices /app_context /= in parameters.
  pose proof (record_eta_projections_convert normalizes injective declared record typed typedHere
    instances parameters headsConverted) as projections.
  pose proof (All2_app _ _ _ _ _ _ _ (cumul_ctx_inst_All2 parameters) projections) as pairs.
  pose proof (normal_derivation_typing Σ (wfΣ := wfΣ) _ arguments) as hciL.
  cbn [normalization_typing] in hciL.
  pose proof (normal_derivation_typing Σ (wfΣ := wfΣ) _ arguments') as hciR.
  cbn [normalization_typing] in hciR.
  pose proof (ctx_inst_typing_transport (fun _ _ h => normal_ctx_bridge_typing wfΣ bridge h) hciR) as hciRΓ.
  pose proof (typing_wf_local typed) as wfΓ.
  assert (walk : args_walk Σ Γ
    (params ++ PCUICCumulativitySpec.record_projections ind md0 id0 u params t')
    (params' ++ PCUICCumulativitySpec.record_projections ind md0 id0 v params' w')
    (List.rev (cstr_telescope ind md0 cd u)) (List.rev (cstr_telescope ind md0 cd v))).
  { unfold cstr_telescope in *. rw -!subst_instance_app_ctx in hciL hciRΓ |- *.
    exact (args_walk_narrow_decl (wfΣ := wfΣ)
      (PCUICConversionBoundary.conv_boundary_ind_lookup (proj1 declared))
      consistent consistent' instances wfΓ hNarrow
      (PCUICConversionBoundary.conv_boundary_cstr_telescope_decl declared) hciL hciRΓ pairs). }
  pose proof (args_declarative_comparison_step termsComplete bridge walk arguments arguments'
    ltac:(cbn [nf_size] in smaller; lia)) as argumentsEqual.
  cbn [normal_form_eqb]. rw !eqb_refl argumentsEqual andb_true_r.
  now apply normal_instance_eqb_spec.
Qed.

Lemma normal_construct_relevant_sort {Γ t ind ctor u args A nA S} :
  deep_normal Σ Γ t (nfConstruct ind ctor u args) A nA S ->
  Sort.is_sprop S = false.
Proof.
  intro cert. unfold deep_normal in cert. depelim cert; try discriminate; assumption.
Qed.

Lemma normal_whnf_record_form {Γ t ind u params n nI S md id cd} :
  declared_constructor Σ (ind, 0) md id cd -> eta_record id = true ->
  deep_normal_whnf Σ Γ t n (tInd ind u params) nI S ->
  ∑ args, n = nfConstruct ind 0 (normal_instance u) args.
Proof.
  intros declared record cert. unfold deep_normal_whnf in cert. depelim cert; try contradiction.
  - exfalso.
    pose proof (proj1 declared) as di. pose proof (proj1 d) as di0.
    unshelve eapply declared_inductive_to_gen in di, di0; tea.
    destruct (declared_inductive_inj di di0) as [_ ->]. congruence.
  - eexists. reflexivity.
  - exfalso.
    pose proof (proj1 declared) as di. pose proof d as di0.
    unshelve eapply declared_inductive_to_gen in di, di0; tea.
    destruct (declared_inductive_inj di di0) as [_ ->]. congruence.
  - exfalso. specialize (e ind u params md id eq_refl (proj1 declared)). congruence.
Qed.

(** Type injectivity recovers the record eta form on an unrestricted target.
    Field comparison then uses only strict children of the supplied form. *)
Theorem record_declarative_comparison_step
    (hNarrow : ConversionNarrowing Σ) (normalizes : DeepNormalizationIn Σ) (injective : Property1 Σ)
    {bound Γ Δ t w ind u nargs m md id cd A B nA mA S S' T} :
  term_comparison_below Σ bound -> normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (ind, 0) md id cd -> eta_record id = true ->
  deep_normal Σ Γ t (nfConstruct ind 0 (normal_instance u) nargs) A nA S ->
  deep_normal Σ Δ w m B mA S' ->
  cumulSpec0 typing Σ Γ Conv t w T ->
  (∑ R, cumulSpec0 typing Σ Γ Conv A B (tSort R)) ->
  nf_size (nfConstruct ind 0 (normal_instance u) nargs) <= bound ->
  normal_form_eqb Σ (nfConstruct ind 0 (normal_instance u) nargs) m = true.
Proof.
  intros termsComplete bridge declared record left right converted [R sourceTypes] smaller.
  pose proof (deep_normal_boundary Σ _ _ _ _ _ _ left) as leftType.
  pose proof (deep_normal_boundary Σ _ _ _ _ _ _ right) as rightType.
  pose proof (conv_types_same_proof_sort normalizes injective bridge
    (deep_type_has_type Σ _ _ _ _ leftType)
    (deep_type_has_type Σ _ _ _ _ rightType) sourceTypes) as sameProofSort.
  assert (rightRelevant : Sort.is_sprop S' = false).
  { rw -sameProofSort. exact (normal_construct_relevant_sort left). }
  destruct (deep_normal_record_certificate wfΣ Γ t A nA S ind u nargs md id cd declared record left)
    as (t' & params & mdL & idL & cdL & redLeft & declaredL & typed & sorted & arguments).
  destruct (deep_normal_reduction_certificate right rightRelevant)
    as (TR & w' & [typeRedRight redRight] & headRight).
  pose proof (normal_reduct_conversion bridge redLeft redRight converted) as headConv.
  pose proof (deep_normal_whnf_boundary Σ _ _ _ _ _ _ headRight) as rightHeadType.
  pose proof (normal_derivation_type_sorting Σ _ rightHeadType) as rightSorted.
  pose proof (normal_derivation_type_sorting Σ _ sorted) as leftSorted.
  destruct (normal_derivation_atom_sound wfΣ _ redLeft) as [tInd0 _].
  destruct (type_conv_ind wfΣ normalizes injective tInd0
    (deep_normal_soundness Σ (wfΣ := wfΣ) _ _ _ _ _ _ left)) as [R0 toInd].
  destruct (reduct_types_conversion normalizes injective bridge
    (cumul_Sym typing Σ Γ Conv _ _ _ toInd) sourceTypes typeRedRight)
    as [R1 recordConversion].
  pose proof (typing_wf_local rightSorted) as wfΔ.
  pose proof (injective Δ Conv _ TR S S' R1
    (dn_whnf_ind Σ Δ ind u params) (deep_type_red_whnf typeRedRight)
    (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ leftSorted) rightSorted
    (normal_ctx_bridge_cumul_reverse wfΣ bridge wfΔ recordConversion)) as agreement.
  destruct (deep_ind_agreement_left agreement)
    as (v & params' & md0 & id0 & node & rest).
  subst TR.
  destruct (normal_whnf_record_form declared record headRight) as (margs & shape).
  subst m.
  exact (record_normal_forms_declarative_comparison_step hNarrow normalizes injective termsComplete bridge
    declared record left right converted smaller).
Qed.

(** For non-record constructors, the argument certificates use the declared
    telescope. Its two instantiations need not have equal annotations. *)
(** Two converted constructor spines whose arguments convert at the left
    declared field types walk the two constructor telescopes. *)
Lemma subst_telescope_one_comm σ b k Δ :
  subst_telescope σ k (subst_telescope [b] k Δ) =
  subst_telescope [subst σ 0 b] k (subst_telescope σ (S k) Δ).
Proof.
  induction Δ as [|d Δ ih] in k |- *; [reflexivity|].
  rw !subst_telescope_cons ih. f_equal.
  rw !compose_map_decl. apply map_decl_ext. intros t.
  pose proof (distr_subst_rec t [b] σ 0 k) as e.
  rw !Nat.add_0_r in e. cbn [length map] in e. rw e. f_equal. lia_f_equal.
Qed.

(** Removing bound variables by substitution from comparisons of lifted
    arguments along a telescope. *)
Lemma cumul_ctx_inst_subst_lifted {Γ Γ' σ} :
  subslet Σ Γ σ Γ' -> wf_local Σ (Γ ,,, Γ') ->
  forall tel xs xs',
  cumul_ctx_inst (fun Ξ a b A => cumulSpec0 typing Σ Ξ Conv a b A) (Γ ,,, Γ')
    (map (lift0 #|σ|) xs) (map (lift0 #|σ|) xs') tel ->
  cumul_ctx_inst (fun Ξ a b A => cumulSpec0 typing Σ Ξ Conv a b A) Γ xs xs'
    (subst_telescope σ 0 tel).
Proof.
  intros sub wfΓh tel xs xs' h.
  remember (map (lift0 #|σ|) xs) as ys eqn:eys.
  remember (map (lift0 #|σ|) xs') as ys' eqn:eys'.
  induction h as [|na' s t i i' inst inst' Δ r c' ih|na' s b t inst inst' Δ c' ih]
    in xs, xs', eys, eys' |- *.
  - destruct xs; [|discriminate]. destruct xs'; [|discriminate]. constructor.
  - destruct xs as [|a xs]; [discriminate|]. destruct xs' as [|a' xs']; [discriminate|].
    cbn in eys, eys'. injection eys as -> ->. injection eys' as -> ->.
    rw subst_telescope_cons. cbn [map_decl vass decl_body decl_type decl_name decl_sort option_map].
    constructor.
    + pose proof (substitution_cumulSpec0_0 (wfΣ := wfΣ) sub wfΓh r) as substituted.
      rw (simpl_subst_k σ a 0 #|σ| eq_refl) (simpl_subst_k σ a' 0 #|σ| eq_refl) in substituted.
      exact substituted.
    + specialize (ih xs xs' eq_refl eq_refl).
      rw subst_telescope_one_comm (simpl_subst_k σ a 0 #|σ| eq_refl) in ih. exact ih.
  - subst. rw subst_telescope_cons. cbn [map_decl vdef decl_body decl_type decl_name decl_sort option_map].
    constructor. specialize (ih xs xs' eq_refl eq_refl).
    rw subst_telescope_one_comm in ih. exact ih.
Qed.

Lemma closed_ctx_subst_id σ ctx : closed_ctx ctx -> subst_context σ 0 ctx = ctx.
Proof.
  generalize 0 at 1 2 as k.
  induction ctx as [|d ctx ih]; intros k; auto.
  rw closedn_ctx_cons subst_context_snoc.
  move/andb_and => /= [Hctx Hd].
  rw ih //. f_equal. rw /subst_decl /map_decl /=.
  destruct d as [na [b|] t sd]; cbn in Hd |- *; unfold test_decl in Hd; cbn in Hd.
  - move/andb_and: Hd => [Hb Ht]. rw !subst_closedn //; eapply closed_upwards; tea; lia.
  - rw subst_closedn //; eapply closed_upwards; tea; lia.
Qed.

(** Two-sided [ctx_inst_app]: comparing a first segment along its telescope
    and the rest along the remaining telescope instantiated by the left
    arguments compares the whole list. *)
Lemma cumul_ctx_inst_app {R : context -> term -> term -> term -> Type}
    {Γ args Δ} (ci : ctx_inst (typing Σ) Γ args Δ) :
  forall args' Δ' xs xs',
  cumul_ctx_inst R Γ args args' Δ ->
  cumul_ctx_inst R Γ xs xs' (subst_telescope (ctx_inst_sub ci) 0 Δ') ->
  cumul_ctx_inst R Γ (args ++ xs) (args' ++ xs') (Δ ++ Δ').
Proof.
  induction ci; intros args' Δ' xs xs' head tail; cbn in *.
  - depelim head. cbn. now rw subst_telescope_empty in tail.
  - depelim head. cbn. constructor; [assumption|].
    rw subst_telescope_app. apply IHci; [assumption|].
    rw subst_app_telescope in tail.
    rw ctx_inst_subst_length subst_telescope_length Nat.add_0_r in tail.
    now rw Nat.add_0_r.
  - depelim head. constructor.
    rw subst_telescope_app. apply IHci; [assumption|].
    rw subst_app_telescope in tail.
    rw ctx_inst_subst_length subst_telescope_length Nat.add_0_r in tail.
    now rw Nat.add_0_r.
Qed.

(** Parameters compared along the declared parameter telescope and fields
    compared along the branch context instantiated by the left parameters
    compare the constructor arguments along the declared telescope. *)
Lemma constructor_fields_cumul_ctx_inst {R : context -> term -> term -> term -> Type}
    {Γ ind ctor md id cd u args args' T} :
  declared_constructor Σ (ind, ctor) md id cd ->
  typing Σ Γ (tConstruct ind ctor u args) T ->
  cumul_ctx_inst R Γ (firstn md.(ind_npars) args) (firstn md.(ind_npars) args')
    (List.rev md.(ind_params)@[u]) ->
  cumul_ctx_inst R Γ (skipn md.(ind_npars) args) (skipn md.(ind_npars) args')
    (List.rev (inst_case_context (firstn md.(ind_npars) args) u
      (cstr_branch_context ind md cd))) ->
  cumul_ctx_inst R Γ args args' (List.rev (cstr_telescope ind md cd u)).
Proof.
  intros declared typed parameters fields.
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.constructor_telescope_typing
    wfΣ declared typed) as walk.
  pose proof (onNpars (on_declared_inductive (proj1 declared)).1) as hnpars.
  unfold cstr_telescope in walk |- *. rw /app_context rev_app_distr in walk |- *.
  pose proof (hsplit := ctx_inst_app_inv walk).
  rw context_assumptions_rev context_assumptions_subst_instance hnpars in hsplit.
  destruct hsplit as [hp hb].
  pose proof (hcs := ctx_inst_context_subst hp).
  pose proof (ctx_inst_length hp) as count.
  rw context_assumptions_rev context_assumptions_subst_instance hnpars in count.
  assert (hctx : subst_context (ctx_inst_sub hp) 0 (subst_instance u cd.(cstr_args)) =
    inst_case_context (firstn md.(ind_npars) args) u (cstr_branch_context ind md cd)).
  { unfold inst_case_context, cstr_branch_context.
    rw (context_subst_subst_extended_subst _ _ _ hcs).
    rw (subst_context_map_subst_expand_lets _ _ _).
    - rw List.length_rev context_assumptions_subst_instance count. exact hnpars.
    - now rw subst_instance_expand_lets_ctx. }
  rw -(firstn_skipn md.(ind_npars) args) -(firstn_skipn md.(ind_npars) args').
  apply (cumul_ctx_inst_app hp); [exact parameters|].
  now rw subst_telescope_subst_context hctx.
Qed.

Lemma constructor_args_walk (hNorm : DeepNormalizationIn Σ) (injective : Property1 Σ)
    {Γ i ctor u u' args args' md id cd T} :
  declared_constructor Σ (i, ctor) md id cd ->
  cumulSpec0 typing Σ Γ Conv
    (tConstruct i ctor u args) (tConstruct i ctor u' args') T ->
  cumul_ctx_inst (fun Ξ t v T => cumulSpec0 typing Σ Ξ Conv t v T)
    Γ args args' (List.rev (cstr_telescope i md cd u)) ->
  args_walk Σ Γ args args' (List.rev (cstr_telescope i md cd u))
    (List.rev (cstr_telescope i md cd u')).
Proof.
  intros declared converted agreement.
  pose proof (converted_constructor_instances wfΣ hNorm injective converted) as instances.
  destruct (cumul_typing wfΣ _ _ _ _ _ converted) as [typed typed'].
  pose proof (typing_wf_local typed) as wfΓ.
  destruct (inversion_tConstruct_decl typed) as (mdL & idL & cdL & declaredL & consistent).
  destruct (inversion_tConstruct_decl typed') as (mdR & idR & cdR & declaredR & consistent').
  pose proof declared as dg. pose proof declaredL as dl. pose proof declaredR as dr.
  unshelve eapply declared_constructor_to_gen in dg, dl, dr; tea.
  destruct (declared_constructor_inj dg dl) as [eqm [eqi eqc]]. subst mdL idL cdL.
  destruct (declared_constructor_inj dg dr) as [eqm' [eqi' eqc']]. subst mdR idR cdR.
  assert (typedAgreement : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args'
    (List.rev (cstr_telescope i md cd u))).
  { eapply cumul_ctx_inst_impl; [exact agreement|].
    intros t v A comparison. exact (comparison, cumul_typing wfΣ _ _ _ _ _ comparison). }
  unfold cstr_telescope in *. rw -!subst_instance_app_ctx in typedAgreement |- *.
  exact (args_walk_instances_decl (wfΣ := wfΣ)
    (PCUICConversionBoundary.conv_boundary_ind_lookup (proj1 declared))
    consistent consistent' instances wfΓ
    (PCUICConversionBoundary.conv_boundary_cstr_telescope_decl declared) typedAgreement).
Qed.

Theorem construct_nonrecord_field_comparison_step
    (hNorm : DeepNormalizationIn Σ) (injective : Property1 Σ)
    {bound Γ Δ i ctor u u' args args' md id cd n m A B nA mA s s' T} :
  term_comparison_below Σ bound -> normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, ctor) md id cd -> eta_record id = false ->
  cumulSpec0 typing Σ Γ Conv
    (tConstruct i ctor u args) (tConstruct i ctor u' args') T ->
  cumul_ctx_inst (fun Ξ t v T => cumulSpec0 typing Σ Ξ Conv t v T)
    Γ args args' (List.rev (cstr_telescope i md cd u)) ->
  deep_normal_whnf Σ Γ (tConstruct i ctor u args)
    (nfConstruct i ctor (normal_instance u) n) A nA s ->
  deep_normal_whnf Σ Δ (tConstruct i ctor u' args')
    (nfConstruct i ctor (normal_instance u') m) B mA s' ->
  nf_size (nfConstruct i ctor (normal_instance u) n) <= bound ->
  normal_form_eqb Σ (nfConstruct i ctor (normal_instance u) n)
    (nfConstruct i ctor (normal_instance u') m) = true.
Proof.
  intros termsComplete bridge declaration nonrecord converted agreement
    left right smaller.
  pose proof (constructor_args_walk hNorm injective declaration converted agreement) as walk.
  destruct (deep_normal_whnf_construct_nonrecord_shape wfΣ Γ _ A nA s
    i ctor u n md id cd declaration nonrecord left)
    as (ar & mdL & idL & cdL & node & declaredL & formsL).
  destruct (deep_normal_whnf_construct_nonrecord_shape wfΣ Δ _ B mA s'
    i ctor u' m md id cd declaration nonrecord right)
    as (ar' & mdR & idR & cdR & node' & declaredR & formsR).
  noconf node. noconf node'.
  pose proof declaration as dg.
  pose proof declaredL as dl. pose proof declaredR as dr.
  unshelve eapply declared_constructor_to_gen in dg, dl, dr; tea.
  destruct (declared_constructor_inj dg dl) as [<- [<- <-]].
  destruct (declared_constructor_inj dg dr) as [<- [<- <-]].
  pose proof (args_declarative_comparison_step termsComplete bridge
    walk formsL formsR
    ltac:(cbn [nf_size] in smaller; lia)) as argumentsEqual.
  pose proof (converted_constructor_instances wfΣ hNorm injective converted) as instances.
  cbn [normal_form_eqb]. rw !eqb_refl argumentsEqual andb_true_r.
  now apply normal_instance_eqb_spec.
Qed.

Theorem construct_nonrecord_declarative_comparison_step
    (hNorm : DeepNormalizationIn Σ) (injective : Property1 Σ)
    {bound Γ Δ i ctor u u' args args' md id cd n m A B nA mA s s' T} :
  term_comparison_below Σ bound -> normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, ctor) md id cd -> eta_record id = false ->
  cumulSpec0 typing Σ Γ Conv
    (tConstruct i ctor u args) (tConstruct i ctor u' args') T ->
  cumul_ctx_inst (fun Ξ t v T => cumulSpec0 typing Σ Ξ Conv t v T)
    Γ args args' (List.rev (cstr_telescope i md cd u)) ->
  deep_normal_whnf Σ Γ (tConstruct i ctor u args)
    (nfConstruct i ctor (normal_instance u) n) A nA s ->
  deep_normal_whnf Σ Δ (tConstruct i ctor u' args')
    (nfConstruct i ctor (normal_instance u') m) B mA s' ->
  nf_size (nfConstruct i ctor (normal_instance u) n) <= bound ->
  normal_form_eqb Σ (nfConstruct i ctor (normal_instance u) n)
    (nfConstruct i ctor (normal_instance u') m) = true.
Proof.
  intros termsComplete bridge declaration nonrecord converted agreement left right smaller.
  exact (construct_nonrecord_field_comparison_step hNorm injective termsComplete bridge
    declaration nonrecord converted agreement left right smaller).
Qed.

(** A generated discriminator supplies the tag equality needed by the
    constructor comparison step. Argument conversion along the declared
    telescope remains an explicit premise. *)
Theorem construct_nonrecord_case_comparison_step
    (hNorm : DeepNormalizationIn Σ) (injective : Property1 Σ)
    {bound Γ Δ i ctor ctor' u u' args args' md id cd n m A B nA mA s s' T
      ci p brs oldT} :
  term_comparison_below Σ bound -> normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, ctor) md id cd -> eta_record id = false ->
  id.(ind_relevance) = Relevant -> ci.(ci_ind) = i ->
  typing Σ Γ (tCase ci p (tConstruct i ctor u args) brs) oldT ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  cumulSpec0 typing Σ Γ Conv
    (tConstruct i ctor u args) (tConstruct i ctor' u' args') T ->
  cumul_ctx_inst (fun Ξ t v T => cumulSpec0 typing Σ Ξ Conv t v T)
    Γ args args' (List.rev (cstr_telescope i md cd u)) ->
  deep_normal_whnf Σ Γ (tConstruct i ctor u args)
    (nfConstruct i ctor (normal_instance u) n) A nA s ->
  deep_normal_whnf Σ Δ (tConstruct i ctor' u' args')
    (nfConstruct i ctor' (normal_instance u') m) B mA s' ->
  nf_size (nfConstruct i ctor (normal_instance u) n) <= bound ->
  normal_form_eqb Σ (nfConstruct i ctor (normal_instance u) n)
    (nfConstruct i ctor' (normal_instance u') m) = true.
Proof.
  intros termsComplete bridge declaration nonrecord relevant family
    typed allowed converted agreement left right smaller.
  subst i.
  pose proof (constructor_tags_equal_from_case hNorm injective
    (proj1 declaration) relevant typed allowed converted) as tags.
  subst ctor'.
  exact (construct_nonrecord_declarative_comparison_step hNorm injective termsComplete bridge
    declaration nonrecord converted agreement left right smaller).
Qed.

(** Both tags and field conversions are recovered by generated observers
    from the declarations and constructor conversion. *)
Theorem indexed_construct_nonrecord_declarative_comparison_step
    (hNorm : DeepNormalizationIn Σ) (injective : Property1 Σ)
    {bound Γ Δ i ctor ctor' u u' args args' md id cd n m A B nA mA s s' T} :
  term_comparison_below Σ bound -> normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, ctor) md id cd -> eta_record id = false ->
  id.(ind_relevance) = Relevant ->
  md.(ind_params) = [] -> assumption_context id.(ind_indices) ->
  (forall k branchDecl, nth_error id.(ind_ctors) k = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  cumulSpec0 typing Σ Γ Conv
    (tConstruct i ctor u args) (tConstruct i ctor' u' args') T ->
  deep_normal_whnf Σ Γ (tConstruct i ctor u args)
    (nfConstruct i ctor (normal_instance u) n) A nA s ->
  deep_normal_whnf Σ Δ (tConstruct i ctor' u' args')
    (nfConstruct i ctor' (normal_instance u') m) B mA s' ->
  nf_size (nfConstruct i ctor (normal_instance u) n) <= bound ->
  normal_form_eqb Σ (nfConstruct i ctor (normal_instance u) n)
    (nfConstruct i ctor' (normal_instance u') m) = true.
Proof.
  intros termsComplete bridge declaration nonrecord relevant noParameters indexAssumptions fields
    finite allowed converted left right smaller.
  pose proof (indexed_constructor_tags_equal hNorm injective declaration relevant
    noParameters indexAssumptions fields finite nonrecord allowed converted) as tags.
  subst ctor'.
  pose proof (observer_tag_elimination_any _ allowed) as unrestricted.
  assert (fieldElimination : forall field d, nth_error cd.(cstr_args) field = Some d ->
    is_allowed_ind_elimination id.(ind_kelim) d.(decl_sort)@[u] ×
    is_allowed_ind_elimination id.(ind_kelim) (Sort.super d.(decl_sort)@[u])).
  { intros field d atField. rw unrestricted. split; reflexivity. }
  pose proof (indexed_constructor_arguments_convert hNorm injective declaration relevant
    noParameters indexAssumptions fields finite nonrecord fieldElimination converted) as agreement.
  exact (construct_nonrecord_field_comparison_step hNorm injective termsComplete bridge
    declaration nonrecord converted agreement left right smaller).
Qed.

(** The sort stored in an inductive type certificate establishes relevance
    of its declared sort, including at a converted universe instance. *)
Lemma nonrecord_ind_type_positive {Γ i u args md id n s} :
  declared_inductive Σ i md id -> eta_record id = false ->
  Sort.is_sprop s = false -> deep_type_whnf Σ Γ (tInd i u args) n s ->
  declarative_positive_type Σ Γ (tInd i u args).
Proof.
  intros declared nonrecord relevant cert. unfold deep_type_whnf in cert. depelim cert.
  all: try solve [exfalso; now eapply deep_whne_not_ind].
  pose proof declared as dg. pose proof d as dg'.
  unshelve eapply declared_inductive_to_gen in dg, dg'; tea.
  destruct (declared_inductive_inj dg dg') as [<- <-].
  eapply dpt_ind; [exact declared|exact nonrecord|].
  apply normal_sort_leqb_spec in e.
  destruct (ind_sort _)@[u] eqn:hs, s; cbn in relevant |- *; try discriminate; try reflexivity; cbn in e; contradiction.
Qed.

Lemma cofix_whnf_inductive_type {Γ t idx nds nargs A nA s} :
  deep_normal_whnf Σ Γ t (nfCoFix idx nds nargs) A nA s ->
  ∑ i u args, A = tInd i u args.
Proof.
  intro cert. unfold deep_normal_whnf in cert. depelim cert; try discriminate.
  - do 3 eexists. reflexivity.
  - match goal with
    | H : certified_derivation Σ (nj_neutral _ _ (nfCoFix _ _ _) _ _) |- _ =>
      pose proof (normal_derivation_neutral_nf Σ _ H) as impossible;
      discriminate impossible
    end.
Qed.

Lemma inductive_typed_term_canonical_type_no_confusion
    (normalizes : DeepNormalizationIn Σ) (typeInjective : Property1 Σ)
    {Γ Δ t u i v args m B mA s' T} :
  normal_ctx_bridge Σ Γ Δ ->
  typing Σ Γ t (tInd i v args) ->
  canonical_type_head m -> deep_normal Σ Δ u m B mA s' ->
  cumulSpec0 typing Σ Γ Conv t u T -> False.
Proof.
  intros bridge leftAtInd shape right converted.
  destruct (normal_canonical_type_certificate shape right) as [R sortedRight].
  pose proof (normal_ctx_bridge_typing wfΣ bridge
    (deep_type_has_type Σ _ _ _ _ sortedRight)) as rightAtSort.
  destruct (annotated_typing_boundary leftAtInd) as [si sortedInd].
  destruct (annotated_typing_boundary rightAtSort) as [sr sortedSort].
  pose proof (converted_types_agree wfΣ normalizes typeInjective converted leftAtInd
    rightAtSort sortedInd sortedSort
    (dn_whnf_ind Σ Γ i v args) (dn_whnf_sort Σ Γ R)) as agreement.
  destruct (deep_ind_agreement_left agreement)
    as (v' & args' & md & id & impossible & rest).
  discriminate impossible.
Qed.

(** A cofixpoint value inhabits an inductive family, whereas a sort,
    product, or inductive type inhabits a universe. Type injectivity keeps
    these forms separate through arbitrary conversion and context changes. *)
Theorem cofix_canonical_type_normal_forms_no_confusion
    (normalizes : DeepNormalizationIn Σ) (typeInjective : Property1 Σ)
    {Γ Δ t u idx nds nargs m A B nA mA s s' T} :
  normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ t (nfCoFix idx nds nargs) A nA s ->
  canonical_type_head m -> deep_normal Σ Δ u m B mA s' ->
  cumulSpec0 typing Σ Γ Conv t u T -> False.
Proof.
  intros bridge left shape right converted.
  unfold deep_normal in left. depelim left; try discriminate.
  destruct (cofix_whnf_inductive_type left3) as (i & v & args & node).
  subst A'.
  destruct (normal_derivation_atom_sound wfΣ _ left2) as [typed reduction].
  exact (inductive_typed_term_canonical_type_no_confusion normalizes typeInjective
    bridge typed shape right converted).
Qed.

Lemma constructor_whnf_inductive_type {Γ t i ctor v args A nA s} :
  deep_normal_whnf Σ Γ t (nfConstruct i ctor v args) A nA s ->
  ∑ j u params, A = tInd j u params.
Proof.
  intro cert. unfold deep_normal_whnf in cert. depelim cert; try discriminate.
  all: try solve [do 3 eexists; reflexivity].
  match goal with
  | H : certified_derivation Σ (nj_neutral _ _ (nfConstruct _ _ _ _) _ _) |- _ =>
    pose proof (normal_derivation_neutral_nf Σ _ H) as impossible;
    discriminate impossible
  end.
Qed.

(** The same exclusion covers constructor forms, including eta-expanded
    records. It does not require constructor-tag or field injectivity. *)
Theorem constructor_canonical_type_normal_forms_no_confusion
    (normalizes : DeepNormalizationIn Σ) (typeInjective : Property1 Σ)
    {Γ Δ t u i ctor v args m A B nA mA s s' T} :
  normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ t (nfConstruct i ctor v args) A nA s ->
  canonical_type_head m -> deep_normal Σ Δ u m B mA s' ->
  cumulSpec0 typing Σ Γ Conv t u T -> False.
Proof.
  intros bridge left shape right converted.
  unfold deep_normal in left. depelim left; try discriminate.
  destruct (constructor_whnf_inductive_type left3) as (j & u' & params & node).
  subst A'.
  destruct (normal_derivation_atom_sound wfΣ _ left2) as [typed reduction].
  exact (inductive_typed_term_canonical_type_no_confusion normalizes typeInjective
    bridge typed shape right converted).
Qed.

Lemma cofix_whnf_positive_type {Γ t idx nds nargs A nA s} :
  deep_normal_whnf Σ Γ t (nfCoFix idx nds nargs) A nA s ->
  Sort.is_sprop s = false -> declarative_positive_type Σ Γ A.
Proof.
  intros cert relevant. unfold deep_normal_whnf in cert. depelim cert; try discriminate.
  - eapply nonrecord_ind_type_positive; eassumption.
  - match goal with
    | H : certified_derivation Σ (nj_neutral _ _ (nfCoFix _ _ _) _ _) |- _ =>
      pose proof (normal_derivation_neutral_nf Σ _ H) as impossible;
      discriminate impossible
    end.
Qed.

Lemma cofix_positive_reduct {Γ t idx nds nargs A nA s} :
  deep_normal Σ Γ t (nfCoFix idx nds nargs) A nA s ->
  ∑ t' A', deep_red_term Σ Γ t t' A' s ×
    (declarative_positive_type Σ Γ A' × typing Σ Γ t' A').
Proof.
  intro cert. unfold deep_normal in cert. depelim cert; try discriminate.
  exists t', A'. split; [exact cert2|]. split;
    [exact (cofix_whnf_positive_type cert3 e)
    |exact (normal_derivation_typing Σ (wfΣ := wfΣ) _ cert3)].
Qed.

(** At a positive type, a cofixpoint spine retains its opaque head during
    normalization: function eta, record eta, and proof erasure are excluded. *)
Lemma positive_cofix_whnf_form
    (normalizes : DeepNormalizationIn Σ) (injective : Property1 Σ)
    {Γ defs idx args n A nA s T} :
  declarative_positive_type Σ Γ T ->
  typing Σ Γ (mkApps (tCoFix defs idx) args) T ->
  deep_normal_whnf Σ Γ (mkApps (tCoFix defs idx) args) n A nA s ->
  ∑ nds nargs, n = nfCoFix idx nds nargs.
Proof.
  intros positive typed cert. unfold deep_normal_whnf in cert. depelim cert.
  all: try head_absurd.
  all: try solve [exfalso; eapply (positive_type_not_product wfΣ normalizes injective);
    eassumption].
  all: try solve [exfalso; eapply (positive_type_not_eta_record wfΣ normalizes injective);
    [exact positive|eapply declared_constructor_inductive'; eassumption|
     eassumption|exact typed|eassumption]].
  all: try solve [exfalso; match goal with
    | H : certified_derivation Σ (nj_neutral _ (mkApps (tCoFix _ _) _) _ _ _) |- _ =>
      exact (whne_not_mkApps_cofix _ _ _ _ (normal_derivation_neutral_whne wfΣ H))
    end].
  match goal with
  | node : mkApps (tCoFix _ _) _ = mkApps (tCoFix _ _) _ |- _ =>
    apply mkApps_notApp_inj in node as [heads spines];
      [noconf heads|reflexivity|reflexivity]
  end.
  do 2 eexists. reflexivity.
Qed.

Lemma positive_cofix_normal_form
    (normalizes : DeepNormalizationIn Σ) (injective : Property1 Σ)
    {Γ defs idx args n A nA s T} :
  declarative_positive_type Σ Γ T ->
  typing Σ Γ (mkApps (tCoFix defs idx) args) T ->
  deep_normal Σ Γ (mkApps (tCoFix defs idx) args) n A nA s ->
  ∑ nds nargs, n = nfCoFix idx nds nargs.
Proof.
  intros positive typed cert. unfold deep_normal in cert. depelim cert.
  - pose proof (whnf_whred_identity wfΣ normalizes injective
      (dn_whnf_cofix_app Σ Γ defs idx args) (deep_red_term_parts cert2).1) as node.
    subst t'. exact (positive_cofix_whnf_form normalizes injective positive typed cert3).
  - exfalso. eapply (positive_type_not_irrelevant wfΣ injective normalizes);
      [exact positive|exact typed|eassumption|].
    exists sSProp. split; [exact (deep_type_has_type Σ _ _ _ _ cert)|reflexivity].
Qed.

(** Cofixpoint block types, bodies, and application annotations may all
    differ by conversion. Both walks use only smaller child forms. *)
Theorem cofix_declarative_comparison_step
    (normalizes : DeepNormalizationIn Σ) (injective : Property1 Σ)
    {bound Γ Δ defs defs' idx args args' nds mds nargs margs A B nA mA s s'} :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  normal_ctx_bridge Σ Γ Δ ->
  cumul_mfixpoint (fun Ξ t u T => cumulSpec0 typing Σ Ξ Conv t u T)
    (compare_sort Σ Conv) Γ defs defs' ->
  All2 (spine_entry_declarative_agreement Σ Γ) args args' ->
  deep_normal Σ Γ (mkApps (tCoFix defs idx) args)
    (nfCoFix idx nds nargs) A nA s ->
  deep_normal Σ Δ (mkApps (tCoFix defs' idx) args')
    (nfCoFix idx mds margs) B mA s' ->
  nf_size (nfCoFix idx nds nargs) <= bound ->
  normal_form_eqb Σ (nfCoFix idx nds nargs) (nfCoFix idx mds margs) = true.
Proof.
  intros typesComplete termsComplete bridge blocks spines left right smaller.
  destruct (deep_normal_cofix_certificate left)
    as (mf & decl & ar & T & TL & reduced & declared & typed & guard & types & bodies & check & block & spine).
  destruct (deep_normal_cofix_certificate right)
    as (mf' & decl' & ar' & T' & TR & reduced' & declared' & typed' & guard' & types' & bodies' & check' & block' & spine').
  pose proof (whnf_whred_identity wfΣ normalizes injective
    (dn_whnf_cofix_app Σ Γ defs idx args) (deep_red_term_parts reduced).1) as node.
  pose proof (whnf_whred_identity wfΣ normalizes injective
    (dn_whnf_cofix_app Σ Δ defs' idx args') (deep_red_term_parts reduced').1) as node'.
  apply mkApps_notApp_inj in node as [head arguments]; [|reflexivity|reflexivity].
  apply mkApps_notApp_inj in node' as [head' arguments']; [|reflexivity|reflexivity].
  noconf head. noconf head'. subst ar ar'.
  pose proof (wf_local_fix_context (typing_wf_local typed) bodies) as wfLeft.
  pose proof (wf_local_fix_context (typing_wf_local typed') bodies') as wfRight.
  pose proof (mfix_declarative_comparison_step typesComplete termsComplete
    bridge wfLeft wfRight blocks block block'
    ltac:(cbn [nf_size] in smaller; lia)) as blocksEqual.
  pose proof (spine_declarative_comparison_step injective typesComplete termsComplete
    bridge spines (mfix_declared_types_conv blocks declared declared') spine spine'
    ltac:(cbn [nf_size] in smaller; lia)) as argumentsEqual.
  cbn [normal_form_eqb]. now rw eqb_refl blocksEqual argumentsEqual.
Qed.


(** Cofixpoint comparison with an arbitrary target form. Source agreement
    supplies the selected index, recursive block, and application spine. *)
Theorem cofix_comparison_from_agreement
    (normalizes : DeepNormalizationIn Σ) (injective : Property1 Σ)
    {bound Γ defs idx args u nds nargs m A B nA mA s s' T} :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  declarative_positive_type Σ Γ T ->
  declarative_neutral_agree Σ Γ (mkApps (tCoFix defs idx) args) u ->
  cumulSpec0 typing Σ Γ Conv (mkApps (tCoFix defs idx) args) u T ->
  deep_normal Σ Γ (mkApps (tCoFix defs idx) args)
    (nfCoFix idx nds nargs) A nA s ->
  deep_normal Σ Γ u m B mA s' ->
  nf_size (nfCoFix idx nds nargs) <= bound ->
  normal_form_eqb Σ (nfCoFix idx nds nargs) m = true.
Proof.
  intros typesComplete termsComplete positive agreement converted left right smaller.
  destruct (declarative_cofix_spine_left agreement)
    as (defs' & args' & node & blocks & spines). subst u.
  destruct (positive_cofix_normal_form normalizes injective positive
    (cumul_typing wfΣ _ _ _ _ _ converted).2 right)
    as (mds & margs & shape). subst m.
  exact (cofix_declarative_comparison_step normalizes injective
    typesComplete termsComplete
    (normal_ctx_bridge_refl (typing_wf_local (cumul_typing wfΣ _ _ _ _ _ converted).1))
    blocks spines left right smaller).
Qed.

(** The cofixpoint branch of the extended declarative injectivity
    hypothesis closes comparison once the smaller forms are comparable. *)
Theorem cofix_comparison_from_injectivity
    (normalizes : DeepNormalizationIn Σ) (typeInjective : Property1 Σ)
    (headInjective : DeclarativeNeutralInjectivity Σ)
    {bound Γ defs idx args u nds nargs m A B nA mA s s' T} :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  declarative_positive_type Σ Γ T ->
  declarative_opaque_head Σ Γ u ->
  cumulSpec0 typing Σ Γ Conv (mkApps (tCoFix defs idx) args) u T ->
  deep_normal Σ Γ (mkApps (tCoFix defs idx) args)
    (nfCoFix idx nds nargs) A nA s ->
  deep_normal Σ Γ u m B mA s' ->
  nf_size (nfCoFix idx nds nargs) <= bound ->
  normal_form_eqb Σ (nfCoFix idx nds nargs) m = true.
Proof.
  intros typesComplete termsComplete positive opaque converted left right smaller.
  exact (cofix_comparison_from_agreement normalizes typeInjective
    typesComplete termsComplete positive
    (headInjective Γ _ _ _ positive (doh_cofix Σ Γ defs idx args) opaque converted)
    converted left right smaller).
Qed.

(** Conversion of arbitrary source terms whose certificates expose cofix
    forms. The indices, block conversions, and spine conversions are derived
    from declarative injectivity at the exposed heads. *)
Theorem cofix_normal_forms_comparison_from_injectivity
    (normalizes : DeepNormalizationIn Σ) (injective : Property1 Σ)
    (headInjective : DeclarativeNeutralInjectivity Σ)
    {bound Γ Δ t u idx idx' nds mds nargs margs A B nA mA s s' T} :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  normal_ctx_bridge Σ Γ Δ ->
  cumulSpec0 typing Σ Γ Conv t u T ->
  deep_normal Σ Γ t (nfCoFix idx nds nargs) A nA s ->
  deep_normal Σ Δ u (nfCoFix idx' mds margs) B mA s' ->
  nf_size (nfCoFix idx nds nargs) <= bound ->
  normal_form_eqb Σ (nfCoFix idx nds nargs) (nfCoFix idx' mds margs) = true.
Proof.
  intros typesComplete termsComplete bridge converted left right smaller.
  unfold deep_normal in left. depelim left; try discriminate.
  pose proof (cofix_whnf_positive_type left3 e) as positive.
  destruct (deep_normal_whnf_cofix_shape left3)
    as (defs & decl & args & R & node & declared & guard & types & bodies & check & block & spine).
  subst t'.
  pose proof (normal_derivation_typing Σ (wfΣ := wfΣ) _ left3) as typed.
  destruct (deep_normal_cofix_certificate right)
    as (defs' & decl' & args' & R' & TR & reduced' & declared' & typed' & guard' & types' & bodies' & check' & block' & spine').
  pose proof (normal_reduct_conversion bridge left2 reduced' converted) as headsConverted.
  destruct (conv_read_at_positive wfΣ normalizes injective headsConverted typed positive)
    as (P & positiveP & headsAtP).
  destruct (declarative_cofix_spine_left
    (headInjective Γ _ _ _ positiveP
      (doh_cofix Σ Γ defs idx args) (doh_cofix Σ Γ defs' idx' args') headsAtP))
    as (mf & ar & headNode & blocks & spines).
  apply mkApps_notApp_inj in headNode as [heads arguments]; [|reflexivity|reflexivity].
  noconf heads. subst ar.
  pose proof (wf_local_fix_context (typing_wf_local typed) bodies) as wfLeft.
  pose proof (wf_local_fix_context (typing_wf_local typed') bodies') as wfRight.
  pose proof (mfix_declarative_comparison_step typesComplete termsComplete
    bridge wfLeft wfRight blocks block block'
    ltac:(cbn [nf_size] in smaller; lia)) as blocksEqual.
  pose proof (spine_declarative_comparison_step injective typesComplete termsComplete
    bridge spines (mfix_declared_types_conv blocks declared declared') spine spine'
    ltac:(cbn [nf_size] in smaller; lia)) as argumentsEqual.
  cbn [normal_form_eqb]. now rw eqb_refl blocksEqual argumentsEqual.
Qed.


(** Generated indexed discriminators distinguish constructor tags after
    reduction, including across converted ambient contexts. *)
Theorem indexed_constructor_normal_form_tags_equal
    (hNorm : DeepNormalizationIn Σ) (injective : Property1 Σ)
    {Γ Δ t v i k k' u u' nargs margs md id cd cd' A B nA mA s s' T} :
  normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, k) md id cd ->
  declared_constructor Σ (i, k') md id cd' ->
  id.(ind_relevance) = Relevant ->
  md.(ind_params) = [] -> assumption_context id.(ind_indices) ->
  (forall j branchDecl, nth_error id.(ind_ctors) j = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  deep_normal Σ Γ t (nfConstruct i k (normal_instance u) nargs) A nA s ->
  deep_normal Σ Δ v (nfConstruct i k' (normal_instance u') margs) B mA s' ->
  cumulSpec0 typing Σ Γ Conv t v T -> k = k'.
Proof.
  intros bridge declared declared' relevant noParameters indices fields finite noEta
    allowed left right converted.
  destruct (deep_normal_construct_nonrecord_certificate wfΣ Γ t A nA s
    i k u nargs md id cd declared noEta left)
    as (args & mdL & idL & cdL & TL & reduced & rest).
  destruct (deep_normal_construct_nonrecord_certificate wfΣ Δ v B mA s'
    i k' u' margs md id cd' declared' noEta right)
    as (args' & mdR & idR & cdR & TR & reduced' & rest').
  pose proof (normal_reduct_conversion bridge reduced reduced' converted) as headsConverted.
  exact (indexed_constructor_tags_equal hNorm injective declared relevant noParameters
    indices fields finite noEta allowed headsConverted).
Qed.

(** Constructor comparison for arbitrary sources whose certificates expose
    indexed constructor forms. The declaration supplies tags and field
    conversions; the induction hypothesis compares only smaller field forms. *)
Theorem indexed_constructor_normal_forms_comparison_step
    (hNorm : DeepNormalizationIn Σ) (injective : Property1 Σ)
    {bound Γ Δ t v i k k' u u' nargs margs md id cd cd' A B nA mA s s' T} :
  term_comparison_below Σ bound -> normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, k) md id cd ->
  declared_constructor Σ (i, k') md id cd' ->
  id.(ind_relevance) = Relevant ->
  md.(ind_params) = [] -> assumption_context id.(ind_indices) ->
  (forall j branchDecl, nth_error id.(ind_ctors) j = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  deep_normal Σ Γ t (nfConstruct i k (normal_instance u) nargs) A nA s ->
  deep_normal Σ Δ v (nfConstruct i k' (normal_instance u') margs) B mA s' ->
  cumulSpec0 typing Σ Γ Conv t v T ->
  nf_size (nfConstruct i k (normal_instance u) nargs) <= bound ->
  normal_form_eqb Σ (nfConstruct i k (normal_instance u) nargs)
    (nfConstruct i k' (normal_instance u') margs) = true.
Proof.
  intros termsComplete bridge declared declared' relevant noParameters indices fields finite noEta
    allowed left right converted smaller.
  destruct (deep_normal_construct_nonrecord_certificate wfΣ Γ t A nA s
    i k u nargs md id cd declared noEta left)
    as (args & mdL & idL & cdL & TL & reduced & declaredL & formsL & typedL).
  destruct (deep_normal_construct_nonrecord_certificate wfΣ Δ v B mA s'
    i k' u' margs md id cd' declared' noEta right)
    as (args' & mdR & idR & cdR & TR & reduced' & declaredR & formsR & typedR).
  pose proof (normal_reduct_conversion bridge reduced reduced' converted) as headsConverted.
  pose proof (indexed_constructor_tags_equal hNorm injective declared relevant noParameters
    indices fields finite noEta allowed headsConverted) as tags.
  subst k'.
  pose proof (observer_tag_elimination_any _ allowed) as unrestricted.
  assert (fieldElimination : forall field d, nth_error cd.(cstr_args) field = Some d ->
    is_allowed_ind_elimination id.(ind_kelim) d.(decl_sort)@[u] ×
    is_allowed_ind_elimination id.(ind_kelim) (Sort.super d.(decl_sort)@[u])).
  { intros field d atField. rw unrestricted. split; reflexivity. }
  pose proof (indexed_constructor_arguments_convert hNorm injective declared relevant noParameters
    indices fields finite noEta fieldElimination headsConverted) as agreement.
  pose proof (constructor_args_walk hNorm injective declared headsConverted agreement) as walk.
  pose proof declared as dg. pose proof declaredL as dl. pose proof declaredR as dr.
  unshelve eapply declared_constructor_to_gen in dg, dl, dr; tea.
  destruct (declared_constructor_inj dg dl) as [<- [<- <-]].
  destruct (declared_constructor_inj dg dr) as [<- [<- <-]].
  pose proof (args_declarative_comparison_step termsComplete bridge walk formsL formsR
    ltac:(cbn [nf_size] in smaller; lia)) as argumentsEqual.
  pose proof (converted_constructor_instances wfΣ hNorm injective headsConverted) as instances.
  cbn [normal_form_eqb]. rw !eqb_refl argumentsEqual andb_true_r.
  now apply normal_instance_eqb_spec.
Qed.

(** The generated case exposes all fields to one neutral handler. Source
    injectivity then compares fields without any normal-form comparison. *)
Theorem constructor_spine_observer_fields_convert
    (hNorm : DeepNormalizationIn Σ) (injective : Property1 Σ) (headInjective : DeclarativeNeutralInjectivity Σ)
    {Γ ind ctor md id cd u u' pars indices args args' handler U} :
  declared_constructor Σ (ind, ctor) md id cd -> id.(ind_relevance) = Relevant ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  #|pars| = md.(ind_npars) ->
  assumption_context id.(ind_indices) ->
  (forall k branchDecl, nth_error id.(ind_ctors) k = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  typing Σ Γ (tConstruct ind ctor u args) (tInd ind u (pars ++ indices)) ->
  typing Σ Γ handler (it_mkProd_or_LetIn
    (inst_case_context pars u (cstr_branch_context ind md cd))
    (Sort.super observer_tag_sort) (tSort observer_tag_sort)) ->
  isApp handler = false -> isFixApp handler = false ->
  quot_kind_of Σ (head handler) = None -> whne Σ Γ handler ->
  cumulSpec0 typing Σ Γ Conv
    (tConstruct ind ctor u args) (tConstruct ind ctor u' args') U ->
  cumul_ctx_inst (fun Ξ a b T => cumulSpec0 typing Σ Ξ Conv a b T) Γ
    (List.skipn md.(ind_npars) args) (List.skipn md.(ind_npars) args')
    (List.rev (inst_case_context pars u (cstr_branch_context ind md cd))).
Proof.
  intros declared relevant consistent parameterCount indicesAssumptions fields
    finite noEta allowed typedConstructor typedHandler head ordinary plain neutral converted.
  pose proof (constructor_spine_observer_typing_parameter_lets declared consistent parameterCount
    indicesAssumptions fields finite noEta allowed typedConstructor typedHandler) as observed.
  set (Δ := inst_case_context pars u (cstr_branch_context ind md cd)) in *.
  set (ci := mk_case_info ind md.(ind_npars) Relevant).
  set (p := parameterized_observer_predicate ind md id u pars indices
    (tSort observer_tag_sort) (Sort.super observer_tag_sort)).
  set (brs := unindexed_observer_branches_from_bodies ind md id
    (constructor_spine_observer_body ctor Δ handler)).
  set (br := mk_branch (cstr_branch_context ind md cd)
    (constructor_spine_observer_body ctor Δ handler ctor cd)).
  change (typing Σ Γ (tCase ci p (tConstruct ind ctor u args) brs)
    (tSort observer_tag_sort)) in observed.
  assert (atBranch : nth_error brs ctor = Some br).
  { unfold brs, br, unindexed_observer_branches_from_bodies. now rw nth_error_mapi (proj2 declared). }
  assert (matches : cumulSpec0 typing Σ Γ Conv
    (tCase ci p (tConstruct ind ctor u args) brs)
    (tCase ci p (tConstruct ind ctor u' args') brs) (tSort observer_tag_sort)).
  { apply (PCUICComputationalNormalSound.ComputationalSoundness.case_scrutinee_comparison_sound wfΣ observed).
    intros A atA.
    destruct (type_conv_ind wfΣ hNorm injective typedConstructor atA) as [S typeConversion].
    eapply cumul_Cumul;
      [exact (conv_read_at_ind wfΣ hNorm injective converted typedConstructor)
      |exact (cumul_typing wfΣ _ _ _ _ _ typeConversion).1|].
    exact (cumul_of_conv (cumul_Sym _ _ _ _ _ _ _ typeConversion)). }
  destruct (constructor_case_branch_data observed) as (br0 & atBranch0 & arity).
  destruct (constructor_case_branch_data (cumul_typing wfΣ _ _ _ _ _ matches).2)
    as (br1 & atBranch1 & arity').
  assert (br0 = br) by congruence. subst br0.
  assert (br1 = br) by congruence. subst br1.
  pose proof (fields ctor cd (proj2 declared)) as fieldAssumptions.
  assert (cache : context_assumptions (cstr_branch_context ind md cd) = #|cd.(cstr_args)|).
  { rw (observer_assumption_context_length _ (observer_assumption_context_expand_lets
      md.(ind_params) cd.(cstr_args) fieldAssumptions)).
    apply expand_lets_ctx_length. }
  change (#|args| = md.(ind_npars) + context_assumptions br.(bcontext))%nat in arity.
  change (#|args'| = md.(ind_npars) + context_assumptions br.(bcontext))%nat in arity'.
  assert (count : #|List.skipn md.(ind_npars) args| = #|cd.(cstr_args)|).
  { rw List.length_skipn. unfold br in arity. cbn in arity.
    rw cache in arity. lia. }
  assert (count' : #|List.skipn md.(ind_npars) args'| = #|cd.(cstr_args)|).
  { rw List.length_skipn. unfold br in arity'. cbn in arity'.
    rw cache in arity'. lia. }
  pose proof (converted_constructor_case_results wfΣ hNorm injective (ci := ci)
    (proj1 declared) relevant atBranch atBranch arity arity' observed converted) as results.
  change (cumulSpec0 typing Σ Γ Conv (iota_red md.(ind_npars) p args br)
    (iota_red md.(ind_npars) p args' br) (tSort observer_tag_sort)) in results.
  unfold br in results.
  rw (constructor_spine_observer_branch_iota_parameter_lets fieldAssumptions count)
    (constructor_spine_observer_branch_iota_parameter_lets fieldAssumptions count') in results.
  pose proof (headInjective Γ _ _ _ (dpt_sort Σ Γ observer_tag_sort)
    (doh_neutral Σ Γ _ (observer_whne_mkApps neutral ordinary plain _))
    (doh_neutral Σ Γ _ (observer_whne_mkApps neutral ordinary plain _)) results) as agreement.
  assert (assumptions : context_assumptions Δ = #|cd.(cstr_args)|).
  { unfold Δ. now rw inst_case_context_assumptions cache. }
  exact (observer_declarative_spine_telescope (Δ := Δ) head head
    (eq_trans assumptions (eq_sym count))
    (eq_trans assumptions (eq_sym count')) agreement).
Qed.

(** Field injectivity at any positive observer result type, including a
    neutral proposition when only Prop elimination is available. *)
Theorem constant_spine_observer_fields_convert_with_lets
    (hNorm : DeepNormalizationIn Σ) (injective : Property1 Σ) (headInjective : DeclarativeNeutralInjectivity Σ)
    {Γ ind ctor md id cd u u' pars indices args args' X sx handler fallback U} :
  declared_constructor Σ (ind, ctor) md id cd -> id.(ind_relevance) = Relevant ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  #|pars| = md.(ind_npars) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) sx ->
  typing Σ Γ (tConstruct ind ctor u args) (tInd ind u (pars ++ indices)) ->
  typing Σ Γ X (tSort sx) -> typing Σ Γ fallback X ->
  declarative_positive_type Σ Γ X ->
  typing Σ Γ handler (it_mkProd_or_LetIn
    (inst_case_context pars u (cstr_branch_context ind md cd))
    sx (lift0 #|inst_case_context pars u (cstr_branch_context ind md cd)| X)) ->
  isApp handler = false -> isFixApp handler = false ->
  quot_kind_of Σ (head handler) = None -> whne Σ Γ handler ->
  cumulSpec0 typing Σ Γ Conv
    (tConstruct ind ctor u args) (tConstruct ind ctor u' args') U ->
  cumul_ctx_inst (fun Ξ a b T => cumulSpec0 typing Σ Ξ Conv a b T) Γ
    (List.skipn md.(ind_npars) args) (List.skipn md.(ind_npars) args')
    (List.rev (inst_case_context pars u (cstr_branch_context ind md cd))).
Proof.
  intros declared relevant consistent parameterCount finite noEta allowed typedConstructor typedX typedFallback positive typedHandler head ordinary plain neutral converted.
  pose proof (constant_spine_observer_typing_with_lets declared consistent parameterCount
    finite noEta allowed typedConstructor typedX typedFallback typedHandler) as observed.
  set (Δ := inst_case_context pars u (cstr_branch_context ind md cd)) in *.
  set (ci := mk_case_info ind md.(ind_npars) (relevance_of_sort sx)).
  set (p := parameterized_observer_predicate ind md id u pars indices
    X sx).
  set (brs := unindexed_observer_branches_from_bodies ind md id
    (constant_spine_observer_body ctor Δ X sx handler fallback)).
  set (br := mk_branch (cstr_branch_context ind md cd)
    (constant_spine_observer_body ctor Δ X sx handler fallback ctor cd)).
  change (typing Σ Γ (tCase ci p (tConstruct ind ctor u args) brs)
    X) in observed.
  assert (atBranch : nth_error brs ctor = Some br).
  { unfold brs, br, unindexed_observer_branches_from_bodies. now rw nth_error_mapi (proj2 declared). }
  assert (matches : cumulSpec0 typing Σ Γ Conv
    (tCase ci p (tConstruct ind ctor u args) brs)
    (tCase ci p (tConstruct ind ctor u' args') brs) X).
  { apply (PCUICComputationalNormalSound.ComputationalSoundness.case_scrutinee_comparison_sound wfΣ observed).
    intros A atA.
    destruct (type_conv_ind wfΣ hNorm injective typedConstructor atA) as [S typeConversion].
    eapply cumul_Cumul;
      [exact (conv_read_at_ind wfΣ hNorm injective converted typedConstructor)
      |exact (cumul_typing wfΣ _ _ _ _ _ typeConversion).1|].
    exact (cumul_of_conv (cumul_Sym _ _ _ _ _ _ _ typeConversion)). }
  destruct (constructor_case_branch_data observed) as (br0 & atBranch0 & arity).
  destruct (constructor_case_branch_data (cumul_typing wfΣ _ _ _ _ _ matches).2)
    as (br1 & atBranch1 & arity').
  assert (br0 = br) by congruence. subst br0.
  assert (br1 = br) by congruence. subst br1.
  assert (cache : context_assumptions (cstr_branch_context ind md cd) =
    context_assumptions cd.(cstr_args)).
  { unfold cstr_branch_context. apply context_assumptions_expand_lets_ctx. }
  change (#|args| = md.(ind_npars) + context_assumptions br.(bcontext))%nat in arity.
  change (#|args'| = md.(ind_npars) + context_assumptions br.(bcontext))%nat in arity'.
  assert (count : #|List.skipn md.(ind_npars) args| = context_assumptions cd.(cstr_args)).
  { rw List.length_skipn. unfold br in arity. cbn in arity.
    rw cache in arity. lia. }
  assert (count' : #|List.skipn md.(ind_npars) args'| = context_assumptions cd.(cstr_args)).
  { rw List.length_skipn. unfold br in arity'. cbn in arity'.
    rw cache in arity'. lia. }
  pose proof (converted_constructor_case_results wfΣ hNorm injective (ci := ci)
    (proj1 declared) relevant atBranch atBranch arity arity' observed converted) as results.
  change (cumulSpec0 typing Σ Γ Conv (iota_red md.(ind_npars) p args br)
    (iota_red md.(ind_npars) p args' br) X) in results.
  unfold br in results.
  rw (constant_spine_observer_branch_iota_with_lets count)
    (constant_spine_observer_branch_iota_with_lets count') in results.
  pose proof (headInjective Γ _ _ _ positive
    (doh_neutral Σ Γ _ (observer_whne_mkApps neutral ordinary plain _))
    (doh_neutral Σ Γ _ (observer_whne_mkApps neutral ordinary plain _)) results) as agreement.
  assert (assumptions : context_assumptions Δ = context_assumptions cd.(cstr_args)).
  { unfold Δ. now rw inst_case_context_assumptions cache. }
  exact (observer_declarative_spine_telescope (Δ := Δ) head head
    (eq_trans assumptions (eq_sym count))
    (eq_trans assumptions (eq_sym count')) agreement).
Qed.

Theorem prop_spine_observer_fields_convert_with_lets
    (hNorm : DeepNormalizationIn Σ) (injective : Property1 Σ) (headInjective : DeclarativeNeutralInjectivity Σ)
    {Γ ind ctor md id cd u u' pars indices args args' X handler fallback U} :
  declared_constructor Σ (ind, ctor) md id cd -> id.(ind_relevance) = Relevant ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  #|pars| = md.(ind_npars) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) sProp ->
  typing Σ Γ (tConstruct ind ctor u args) (tInd ind u (pars ++ indices)) ->
  typing Σ Γ X (tSort sProp) -> typing Σ Γ fallback X ->
  whne Σ Γ X ->
  typing Σ Γ handler (it_mkProd_or_LetIn
    (inst_case_context pars u (cstr_branch_context ind md cd))
    sProp (lift0 #|inst_case_context pars u (cstr_branch_context ind md cd)| X)) ->
  isApp handler = false -> isFixApp handler = false ->
  quot_kind_of Σ (head handler) = None -> whne Σ Γ handler ->
  cumulSpec0 typing Σ Γ Conv
    (tConstruct ind ctor u args) (tConstruct ind ctor u' args') U ->
  cumul_ctx_inst (fun Ξ a b T => cumulSpec0 typing Σ Ξ Conv a b T) Γ
    (List.skipn md.(ind_npars) args) (List.skipn md.(ind_npars) args')
    (List.rev (inst_case_context pars u (cstr_branch_context ind md cd))).
Proof.
  intros declared relevant consistent parameterCount finite noEta allowed typedConstructor typedX typedFallback neutralX
    typedHandler head ordinary plain neutral converted.
  exact (constant_spine_observer_fields_convert_with_lets hNorm injective headInjective
    declared relevant consistent parameterCount finite noEta allowed typedConstructor typedX typedFallback
    (dpt_neutral Σ Γ X sProp neutralX typedX eq_refl)
    typedHandler head ordinary plain neutral converted).
Qed.

Definition observer_proposition_name : binder_annot name :=
  {| binder_name := nAnon;
     binder_relevance := relevance_of_sort (Sort.super sProp) |}.

Definition observer_proof_name : binder_annot name :=
  {| binder_name := nAnon; binder_relevance := relevance_of_sort (sProp : sort) |}.

(** An inhabited proposition supplies a substitution for a fresh proposition
    and its fresh proof. The proposition remains neutral while observing
    constructor fields. *)
Lemma fresh_observer_proposition {Γ P p} :
  typing Σ Γ P (tSort sProp) -> typing Σ Γ p P ->
  let declarations :=
    [vass observer_proof_name sProp (tRel 0);
     vass observer_proposition_name (Sort.super sProp) (tSort sProp)] in
  wf_local Σ (Γ ,,, declarations) ×
  typing Σ (Γ ,,, declarations) (tRel 1) (tSort sProp) ×
  typing Σ (Γ ,,, declarations) (tRel 0) (tRel 1) ×
  subslet Σ Γ [p; P] declarations.
Proof.
  intros typedP typedp. cbn zeta.
  pose proof (typing_wf_local typedP) as wfΓ.
  pose proof (type_Sort Σ Γ sProp wfΓ (typing_wf_sort wfΣ typedP)) as sortedProp.
  assert (judgeP : lift_typing typing Σ Γ
    (j_vass_s observer_proposition_name (tSort sProp) (Sort.super sProp))).
  { split; [exact tt|]. exists (Sort.super sProp).
    split; [exact sortedProp|]. now split. }
  pose proof (localenv_cons_abs wfΓ judgeP) as wfP.
  pose proof (type_Rel Σ _ 0 _ wfP eq_refl) as typedVariableP.
  change (typing Σ
    (Γ ,, vass observer_proposition_name (Sort.super sProp) (tSort sProp))
    (tRel 0) (tSort sProp)) in typedVariableP.
  assert (judgep : lift_typing typing Σ
    (Γ ,, vass observer_proposition_name (Sort.super sProp) (tSort sProp))
    (j_vass_s observer_proof_name (tRel 0) sProp)).
  { split; [exact tt|]. exists sProp.
    split; [exact typedVariableP|]. now split. }
  pose proof (localenv_cons_abs wfP judgep) as wfPp.
  split; [exact wfPp|].
  split; [exact (type_Rel Σ _ 1 _ wfPp eq_refl)|].
  split; [exact (type_Rel Σ _ 0 _ wfPp eq_refl)|].
  apply cons_let_ass; [exact (subslet_ass_tip typedP)|].
  rw (subst_rel_eq [P] 0 0 P 0 eq_refl eq_refl) lift0_id. exact typedp.
Qed.

(** A fresh handler is inhabited by the constant function returning Type₀.
    Substituting that inhabitant removes the auxiliary context from the field
    conversions supplied by declarative neutral injectivity. *)
Theorem constructor_spine_observer_fields_convert_with_lets
    (hNorm : DeepNormalizationIn Σ) (injective : Property1 Σ) (headInjective : DeclarativeNeutralInjectivity Σ)
    {Γ ind ctor md id cd u u' pars indices args args' handler U} :
  declared_constructor Σ (ind, ctor) md id cd -> id.(ind_relevance) = Relevant ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  #|pars| = md.(ind_npars) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  typing Σ Γ (tConstruct ind ctor u args) (tInd ind u (pars ++ indices)) ->
  typing Σ Γ handler (it_mkProd_or_LetIn
    (inst_case_context pars u (cstr_branch_context ind md cd))
    (Sort.super observer_tag_sort) (tSort observer_tag_sort)) ->
  isApp handler = false -> isFixApp handler = false ->
  quot_kind_of Σ (head handler) = None -> whne Σ Γ handler ->
  cumulSpec0 typing Σ Γ Conv
    (tConstruct ind ctor u args) (tConstruct ind ctor u' args') U ->
  cumul_ctx_inst (fun Ξ a b T => cumulSpec0 typing Σ Ξ Conv a b T) Γ
    (List.skipn md.(ind_npars) args) (List.skipn md.(ind_npars) args')
    (List.rev (inst_case_context pars u (cstr_branch_context ind md cd))).
Proof.
  intros declared relevant consistent parameterCount finite noEta allowed
    typedConstructor typedHandler head ordinary plain neutral converted.
  pose proof (typing_wf_local typedConstructor) as wfΓ.
  pose proof (type_Sort Σ Γ observer_tag_sort wfΓ
    (wf_sort_super (wf_sort_type0 Σ))) as typedX.
  pose proof (type_Sort Σ Γ Sort.type0 wfΓ (wf_sort_type0 Σ)) as typedFallback.
  exact (constant_spine_observer_fields_convert_with_lets hNorm injective headInjective
    declared relevant consistent parameterCount finite noEta allowed typedConstructor
    typedX typedFallback (dpt_sort Σ Γ observer_tag_sort)
    typedHandler head ordinary plain neutral converted).
Qed.

Theorem parameterized_constructor_arguments_convert_with_lets
    (hNorm : DeepNormalizationIn Σ) (injective : Property1 Σ) (headInjective : DeclarativeNeutralInjectivity Σ)
    {Γ ind ctor md id cd u u' args args' U} :
  declared_constructor Σ (ind, ctor) md id cd -> id.(ind_relevance) = Relevant ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  cumulSpec0 typing Σ Γ Conv
    (tConstruct ind ctor u args) (tConstruct ind ctor u' args') U ->
  cumul_ctx_inst (fun Ξ a b T => cumulSpec0 typing Σ Ξ Conv a b T) Γ args args'
    (List.rev (cstr_telescope ind md cd u)).
Proof.
  intros declared relevant finite noEta allowed converted.
  destruct (cumul_typing wfΣ _ _ _ _ _ converted) as [typed typed'].
  destruct (constructor_at_parameterized_family declared typed)
    as [consistent [parameterCount principal]].
  set (pars := firstn md.(ind_npars) args) in *.
  set (indices := cstr_node_indices ind md cd u args) in *.
  set (Δ := inst_case_context pars u (cstr_branch_context ind md cd)).
  pose proof (constructor_observer_branch_contexts declared typed ctor cd (proj2 declared)) as wfΔ.
  change (wf_local Σ (Γ ,,, Δ)) in wfΔ.
  pose proof (type_Sort Σ (Γ ,,, Δ) observer_tag_sort wfΔ
    (wf_sort_super (wf_sort_type0 Σ))) as sortedResult.
  pose proof (type_annotated_prod sortedResult) as sortedHandler.
  set (H := it_mkProd_or_LetIn Δ (Sort.super observer_tag_sort) (tSort observer_tag_sort)) in *.
  set (sH := it_sort_of_prod Δ (Sort.super observer_tag_sort)) in *.
  pose proof (type_annotated_lambda_prod
    (type_Sort Σ (Γ ,,, Δ) Sort.type0 wfΔ (wf_sort_type0 Σ)) sortedResult) as typedConstant.
  set (constant := it_mkLambda_or_LetIn Δ (tSort observer_tag_sort)
    (Sort.super observer_tag_sort) (tSort Sort.type0)) in *.
  pose proof (typing_wf_local typed) as wfΓ.
  set (handlerName := {| binder_name := nAnon; binder_relevance := relevance_of_sort sH |}).
  assert (judge : lift_typing typing Σ Γ (j_vass_s handlerName H sH)).
  { split; [exact tt|]. exists sH. split; [exact sortedHandler|]. now split. }
  set (Γh := Γ ,, vass handlerName sH H).
  assert (wfHandlerContext : wf_local Σ Γh).
  { exact (localenv_cons_abs wfΓ judge). }
  assert (closedCache : closedn_ctx #|pars| (cstr_branch_context ind md cd)).
  { pose proof (closed_wf_local wfΣ
      (PCUICConversionBoundary.conv_boundary_cstr_telescope (Γ := []) localenv_nil declared consistent)) as closedTelescope.
    rw app_context_nil_l /cstr_telescope -subst_instance_app_ctx
      closedn_subst_instance_context in closedTelescope.
    rw parameterCount -(onNpars (on_declared_inductive (proj1 declared)).1).
    exact (closed_ctx_expand_lets _ _ closedTelescope). }
  assert (contextLift : inst_case_context (map (lift0 1) pars) u (cstr_branch_context ind md cd) =
    lift_context 1 0 Δ).
  { unfold Δ. symmetry. exact (observer_lift_inst_case_context 1 pars u _ closedCache). }
  pose proof (type_Rel Σ Γh 0 (vass handlerName sH H) wfHandlerContext eq_refl) as typedHandler.
  change (typing Σ Γh (tRel 0) (lift0 1 H)) in typedHandler.
  unfold H in typedHandler. rw lift_it_mkProd_or_LetIn in typedHandler.
  cbn -[lift_context] in typedHandler. rw -contextLift in typedHandler.
  pose proof (weakening Σ Γ [vass handlerName sH H] _ _ wfΣ wfHandlerContext principal)
    as liftedConstructor.
  change (typing Σ Γh (tConstruct ind ctor u (map (lift0 1) args))
    (tInd ind u (map (lift0 1) (pars ++ indices)))) in liftedConstructor.
  rw map_app in liftedConstructor.
  pose proof (weakening_cumulSpec0_0 (wfΣ := wfΣ) (Γ' := [vass handlerName sH H])
    wfHandlerContext (typing_closed_context typed) converted) as liftedConversion.
  change (cumulSpec0 typing Σ Γh Conv
    (tConstruct ind ctor u (map (lift0 1) args))
    (tConstruct ind ctor u' (map (lift0 1) args')) (lift0 1 U)) in liftedConversion.
  pose proof (constructor_spine_observer_fields_convert_with_lets hNorm injective headInjective
    (pars := map (lift0 1) pars) (indices := map (lift0 1) indices) declared relevant
    consistent ltac:(now rw length_map) finite noEta allowed
    liftedConstructor typedHandler eq_refl eq_refl eq_refl
    (dn_whne_rel Σ Γh 0 eq_refl) liftedConversion) as observedFields.
  rw -!map_skipn in observedFields.
  rw contextLift in observedFields.
  pose proof (cumul_ctx_inst_subst_lifted (Γ' := [vass handlerName sH H])
    (subslet_ass_tip (na := handlerName) (sT := sH) typedConstant)
    wfHandlerContext _ _ _ observedFields)
    as fieldConversions.
  rw subst_telescope_subst_context (subst_context_lift_cancel [constant] 0 1 Δ eq_refl)
    in fieldConversions.
  exact (constructor_fields_cumul_ctx_inst declared typed
    (constructor_parameters_convert hNorm injective declared declared converted)
    fieldConversions).
Qed.

Theorem parameterized_constructor_arguments_convert
    (hNorm : DeepNormalizationIn Σ) (injective : Property1 Σ) (headInjective : DeclarativeNeutralInjectivity Σ)
    {Γ ind ctor md id cd u u' args args' U} :
  declared_constructor Σ (ind, ctor) md id cd -> id.(ind_relevance) = Relevant ->
  assumption_context id.(ind_indices) ->
  (forall k branchDecl, nth_error id.(ind_ctors) k = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  cumulSpec0 typing Σ Γ Conv
    (tConstruct ind ctor u args) (tConstruct ind ctor u' args') U ->
  cumul_ctx_inst (fun Ξ a b T => cumulSpec0 typing Σ Ξ Conv a b T) Γ args args'
    (List.rev (cstr_telescope ind md cd u)).
Proof.
  intros declared relevant _ _ finite noEta allowed converted.
  exact (parameterized_constructor_arguments_convert_with_lets hNorm injective headInjective
    declared relevant finite noEta allowed converted).
Qed.


Theorem parameterized_constructor_arguments_convert_at_prop_variable_with_lets
    (hNorm : DeepNormalizationIn Σ) (injective : Property1 Σ) (headInjective : DeclarativeNeutralInjectivity Σ)
    {Γ ind ctor md id cd u u' args args' U proposition fallback} :
  declared_constructor Σ (ind, ctor) md id cd -> id.(ind_relevance) = Relevant ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) sProp ->
  option_map decl_body (nth_error Γ proposition) = Some None ->
  typing Σ Γ (tRel proposition) (tSort sProp) ->
  typing Σ Γ fallback (tRel proposition) ->
  cumulSpec0 typing Σ Γ Conv
    (tConstruct ind ctor u args) (tConstruct ind ctor u' args') U ->
  cumul_ctx_inst (fun Ξ a b T => cumulSpec0 typing Σ Ξ Conv a b T) Γ args args'
    (List.rev (cstr_telescope ind md cd u)).
Proof.
  intros declared relevant finite noEta allowed propositionAssumption typedProposition typedFallback converted.
  destruct (cumul_typing wfΣ _ _ _ _ _ converted) as [typed typed'].
  destruct (constructor_at_parameterized_family declared typed)
    as [consistent [parameterCount principal]].
  set (pars := firstn md.(ind_npars) args) in *.
  set (indices := cstr_node_indices ind md cd u args) in *.
  set (Δ := inst_case_context pars u (cstr_branch_context ind md cd)).
  pose proof (constructor_observer_branch_contexts declared typed ctor cd (proj2 declared)) as wfΔ.
  change (wf_local Σ (Γ ,,, Δ)) in wfΔ.
  pose proof (weakening Σ Γ Δ _ _ wfΣ wfΔ typedProposition) as sortedResult.
  change (typing Σ (Γ ,,, Δ) (lift0 #|Δ| (tRel proposition)) (tSort sProp))
    in sortedResult.
  pose proof (type_annotated_prod sortedResult) as sortedHandler.
  set (H := it_mkProd_or_LetIn Δ sProp (lift0 #|Δ| (tRel proposition))) in *.
  set (sH := it_sort_of_prod Δ sProp) in *.
  pose proof (weakening Σ Γ Δ _ _ wfΣ wfΔ typedFallback) as liftedFallback.
  pose proof (type_annotated_lambda_prod liftedFallback sortedResult) as typedConstant.
  set (constant := it_mkLambda_or_LetIn Δ (lift0 #|Δ| (tRel proposition))
    sProp (lift0 #|Δ| fallback)) in *.
  pose proof (typing_wf_local typed) as wfΓ.
  set (handlerName := {| binder_name := nAnon; binder_relevance := relevance_of_sort sH |}).
  assert (judge : lift_typing typing Σ Γ (j_vass_s handlerName H sH)).
  { split; [exact tt|]. exists sH. split; [exact sortedHandler|]. now split. }
  set (Γh := Γ ,, vass handlerName sH H).
  assert (wfHandlerContext : wf_local Σ Γh).
  { exact (localenv_cons_abs wfΓ judge). }
  assert (closedCache : closedn_ctx #|pars| (cstr_branch_context ind md cd)).
  { pose proof (closed_wf_local wfΣ
      (PCUICConversionBoundary.conv_boundary_cstr_telescope (Γ := []) localenv_nil declared consistent)) as closedTelescope.
    rw app_context_nil_l /cstr_telescope -subst_instance_app_ctx
      closedn_subst_instance_context in closedTelescope.
    rw parameterCount -(onNpars (on_declared_inductive (proj1 declared)).1).
    exact (closed_ctx_expand_lets _ _ closedTelescope). }
  assert (contextLift : inst_case_context (map (lift0 1) pars) u (cstr_branch_context ind md cd) =
    lift_context 1 0 Δ).
  { unfold Δ. symmetry. exact (observer_lift_inst_case_context 1 pars u _ closedCache). }
  pose proof (type_Rel Σ Γh 0 (vass handlerName sH H) wfHandlerContext eq_refl) as typedHandler.
  change (typing Σ Γh (tRel 0) (lift0 1 H)) in typedHandler.
  unfold H in typedHandler. rw lift_it_mkProd_or_LetIn in typedHandler.
  rw Nat.add_0_r in typedHandler.
  assert (codomainLift : lift 1 #|Δ| (lift0 #|Δ| (tRel proposition)) =
    lift0 #|lift_context 1 0 Δ| (tRel (S proposition))).
  { rw lift_context_length !lift_rel_ge; try lia. f_equal. lia. }
  rw codomainLift -contextLift in typedHandler.
  pose proof (weakening Σ Γ [vass handlerName sH H] _ _ wfΣ
    wfHandlerContext typedProposition) as liftedProposition.
  change (typing Σ Γh (tRel (S proposition)) (tSort sProp)) in liftedProposition.
  pose proof (weakening Σ Γ [vass handlerName sH H] _ _ wfΣ
    wfHandlerContext typedFallback) as handlerFallback.
  change (typing Σ Γh (lift0 1 fallback) (tRel (S proposition))) in handlerFallback.
  pose proof (weakening Σ Γ [vass handlerName sH H] _ _ wfΣ wfHandlerContext principal)
    as liftedConstructor.
  change (typing Σ Γh (tConstruct ind ctor u (map (lift0 1) args))
    (tInd ind u (map (lift0 1) (pars ++ indices)))) in liftedConstructor.
  rw map_app in liftedConstructor.
  pose proof (weakening_cumulSpec0_0 (wfΣ := wfΣ) (Γ' := [vass handlerName sH H])
    wfHandlerContext (typing_closed_context typed) converted) as liftedConversion.
  change (cumulSpec0 typing Σ Γh Conv
    (tConstruct ind ctor u (map (lift0 1) args))
    (tConstruct ind ctor u' (map (lift0 1) args')) (lift0 1 U)) in liftedConversion.
  pose proof (prop_spine_observer_fields_convert_with_lets hNorm injective headInjective
    (pars := map (lift0 1) pars) (indices := map (lift0 1) indices) declared relevant
    consistent ltac:(now rw length_map) finite noEta allowed
    liftedConstructor liftedProposition handlerFallback
    (dn_whne_rel Σ Γh (S proposition) propositionAssumption) typedHandler eq_refl eq_refl eq_refl
    (dn_whne_rel Σ Γh 0 eq_refl) liftedConversion) as observedFields.
  rw -!map_skipn in observedFields.
  rw contextLift in observedFields.
  pose proof (cumul_ctx_inst_subst_lifted (Γ' := [vass handlerName sH H])
    (subslet_ass_tip (na := handlerName) (sT := sH) typedConstant)
    wfHandlerContext _ _ _ observedFields) as fieldConversions.
  rw subst_telescope_subst_context (subst_context_lift_cancel [constant] 0 1 Δ eq_refl)
    in fieldConversions.
  exact (constructor_fields_cumul_ctx_inst declared typed
    (constructor_parameters_convert hNorm injective declared declared converted)
    fieldConversions).
Qed.

(** Restricted elimination observes fields in Prop. Fresh variables keep the
    result proposition neutral; an inhabited proposition removes them again. *)
Theorem parameterized_constructor_arguments_convert_prop_with_lets
    (hNorm : DeepNormalizationIn Σ) (injective : Property1 Σ) (headInjective : DeclarativeNeutralInjectivity Σ)
    {Γ ind ctor md id cd u u' args args' U P p} :
  declared_constructor Σ (ind, ctor) md id cd -> id.(ind_relevance) = Relevant ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) sProp ->
  typing Σ Γ P (tSort sProp) -> typing Σ Γ p P ->
  cumulSpec0 typing Σ Γ Conv
    (tConstruct ind ctor u args) (tConstruct ind ctor u' args') U ->
  cumul_ctx_inst (fun Ξ a b T => cumulSpec0 typing Σ Ξ Conv a b T) Γ args args'
    (List.rev (cstr_telescope ind md cd u)).
Proof.
  intros declared relevant finite noEta allowed typedP typedp converted.
  destruct (fresh_observer_proposition typedP typedp)
    as [wfFresh [typedVariableP [typedVariablep replaceVariables]]].
  set (declarations :=
    [vass observer_proof_name sProp (tRel 0);
     vass observer_proposition_name (Sort.super sProp) (tSort sProp)]) in *.
  pose proof (weakening_cumulSpec0_0 (wfΣ := wfΣ) (Γ' := declarations)
    wfFresh (typing_closed_context typedP) converted) as liftedConversion.
  change (cumulSpec0 typing Σ (Γ ,,, declarations) Conv
    (tConstruct ind ctor u (map (lift0 2) args))
    (tConstruct ind ctor u' (map (lift0 2) args')) (lift0 2 U)) in liftedConversion.
  pose proof (parameterized_constructor_arguments_convert_at_prop_variable_with_lets
    (Γ := Γ ,,, declarations) (proposition := 1)
    hNorm injective headInjective declared relevant finite noEta allowed
    eq_refl typedVariableP typedVariablep liftedConversion) as observations.
  pose proof (cumul_ctx_inst_subst_lifted replaceVariables wfFresh _ _ _ observations)
    as substituted.
  pose proof (cumul_typing wfΣ _ _ _ _ _ converted).1 as typed.
  pose proof (constructor_instance_consistent declared typed) as consistent.
  pose proof (closed_wf_local wfΣ (PCUICConversionBoundary.conv_boundary_cstr_telescope
    (Γ := []) localenv_nil declared consistent)) as closedTelescope.
  rw app_context_nil_l in closedTelescope.
  rw subst_telescope_subst_context (closed_ctx_subst_id _ _ closedTelescope) in substituted.
  exact substituted.
Qed.

Theorem prop_constructor_arguments_convert_with_lets
    (hNorm : DeepNormalizationIn Σ) (injective : Property1 Σ) (headInjective : DeclarativeNeutralInjectivity Σ)
    {Γ ind ctor md id cd u u' args args' U} :
  declared_constructor Σ (ind, ctor) md id cd -> id.(ind_relevance) = Relevant ->
  id.(ind_sort) = sProp ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) sProp ->
  cumulSpec0 typing Σ Γ Conv
    (tConstruct ind ctor u args) (tConstruct ind ctor u' args') U ->
  cumul_ctx_inst (fun Ξ a b T => cumulSpec0 typing Σ Ξ Conv a b T) Γ args args'
    (List.rev (cstr_telescope ind md cd u)).
Proof.
  intros declared relevant prop finite noEta allowed converted.
  pose proof (cumul_typing wfΣ _ _ _ _ _ converted).1 as typed.
  pose proof (constructor_instance_consistent declared typed) as consistent.
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.constructor_telescope_typing
    wfΣ declared typed) as walk.
  pose proof (type_Construct Σ Γ ind ctor u args md id cd (typing_wf_local typed)
    declared consistent walk) as principal.
  pose proof (PCUICConversionBoundary.conv_boundary_cstr_type_sorting
    (typing_wf_local typed) declared consistent walk) as sorted.
  rw prop in sorted.
  exact (parameterized_constructor_arguments_convert_prop_with_lets hNorm injective headInjective
    declared relevant finite noEta allowed sorted principal converted).
Qed.

Theorem parameterized_construct_nonrecord_declarative_comparison_step
    (hNorm : DeepNormalizationIn Σ) (injective : Property1 Σ) (headInjective : DeclarativeNeutralInjectivity Σ)
    {bound Γ Δ i ctor ctor' u u' args args' md id cd n m A B nA mA s s' T} :
  term_comparison_below Σ bound -> normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, ctor) md id cd -> eta_record id = false ->
  id.(ind_relevance) = Relevant ->
  assumption_context id.(ind_indices) ->
  (forall k branchDecl, nth_error id.(ind_ctors) k = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  cumulSpec0 typing Σ Γ Conv
    (tConstruct i ctor u args) (tConstruct i ctor' u' args') T ->
  deep_normal_whnf Σ Γ (tConstruct i ctor u args)
    (nfConstruct i ctor (normal_instance u) n) A nA s ->
  deep_normal_whnf Σ Δ (tConstruct i ctor' u' args')
    (nfConstruct i ctor' (normal_instance u') m) B mA s' ->
  nf_size (nfConstruct i ctor (normal_instance u) n) <= bound ->
  normal_form_eqb Σ (nfConstruct i ctor (normal_instance u) n)
    (nfConstruct i ctor' (normal_instance u') m) = true.
Proof.
  intros termsComplete bridge declaration nonrecord relevant indexAssumptions fields
    finite allowed converted left right smaller.
  pose proof (parameterized_constructor_tags_equal hNorm injective declaration relevant
    indexAssumptions fields finite nonrecord allowed converted) as tags.
  subst ctor'.
  pose proof (parameterized_constructor_arguments_convert hNorm injective headInjective declaration relevant
    indexAssumptions fields finite nonrecord allowed converted) as agreement.
  exact (construct_nonrecord_field_comparison_step hNorm injective termsComplete bridge
    declaration nonrecord converted agreement left right smaller).
Qed.

Theorem parameterized_constructor_normal_forms_comparison_step_with_lets
    (hNorm : DeepNormalizationIn Σ) (injective : Property1 Σ) (headInjective : DeclarativeNeutralInjectivity Σ)
    {bound Γ Δ t v i k k' u u' nargs margs md id cd cd' A B nA mA s s' T} :
  term_comparison_below Σ bound -> normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, k) md id cd ->
  declared_constructor Σ (i, k') md id cd' ->
  id.(ind_relevance) = Relevant ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  deep_normal Σ Γ t (nfConstruct i k (normal_instance u) nargs) A nA s ->
  deep_normal Σ Δ v (nfConstruct i k' (normal_instance u') margs) B mA s' ->
  cumulSpec0 typing Σ Γ Conv t v T ->
  nf_size (nfConstruct i k (normal_instance u) nargs) <= bound ->
  normal_form_eqb Σ (nfConstruct i k (normal_instance u) nargs)
    (nfConstruct i k' (normal_instance u') margs) = true.
Proof.
  intros termsComplete bridge declared declared' relevant finite noEta
    allowed left right converted smaller.
  destruct (deep_normal_construct_nonrecord_certificate wfΣ Γ t A nA s
    i k u nargs md id cd declared noEta left)
    as (args & mdL & idL & cdL & TL & reduced & declaredL & formsL & typedL).
  destruct (deep_normal_construct_nonrecord_certificate wfΣ Δ v B mA s'
    i k' u' margs md id cd' declared' noEta right)
    as (args' & mdR & idR & cdR & TR & reduced' & declaredR & formsR & typedR).
  pose proof (normal_reduct_conversion bridge reduced reduced' converted) as headsConverted.
  pose proof (parameterized_constructor_tags_equal_with_lets hNorm injective declared relevant
    finite noEta allowed headsConverted) as tags.
  subst k'.
  pose proof (parameterized_constructor_arguments_convert_with_lets hNorm injective headInjective declared relevant
    finite noEta allowed headsConverted) as agreement.
  pose proof (constructor_args_walk hNorm injective declared headsConverted agreement) as walk.
  pose proof declared as dg. pose proof declaredL as dl. pose proof declaredR as dr.
  unshelve eapply declared_constructor_to_gen in dg, dl, dr; tea.
  destruct (declared_constructor_inj dg dl) as [<- [<- <-]].
  destruct (declared_constructor_inj dg dr) as [<- [<- <-]].
  pose proof (args_declarative_comparison_step termsComplete bridge walk formsL formsR
    ltac:(cbn [nf_size] in smaller; lia)) as argumentsEqual.
  pose proof (converted_constructor_instances wfΣ hNorm injective headsConverted) as instances.
  cbn [normal_form_eqb]. rw !eqb_refl argumentsEqual andb_true_r.
  now apply normal_instance_eqb_spec.
Qed.

Theorem parameterized_constructor_normal_forms_comparison_step
    (hNorm : DeepNormalizationIn Σ) (injective : Property1 Σ) (headInjective : DeclarativeNeutralInjectivity Σ)
    {bound Γ Δ t v i k k' u u' nargs margs md id cd cd' A B nA mA s s' T} :
  term_comparison_below Σ bound -> normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, k) md id cd ->
  declared_constructor Σ (i, k') md id cd' ->
  id.(ind_relevance) = Relevant ->
  assumption_context id.(ind_indices) ->
  (forall j branchDecl, nth_error id.(ind_ctors) j = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  deep_normal Σ Γ t (nfConstruct i k (normal_instance u) nargs) A nA s ->
  deep_normal Σ Δ v (nfConstruct i k' (normal_instance u') margs) B mA s' ->
  cumulSpec0 typing Σ Γ Conv t v T ->
  nf_size (nfConstruct i k (normal_instance u) nargs) <= bound ->
  normal_form_eqb Σ (nfConstruct i k (normal_instance u) nargs)
    (nfConstruct i k' (normal_instance u') margs) = true.
Proof.
  intros termsComplete bridge declared declared' relevant indices fields finite noEta
    allowed left right converted smaller.
  destruct (deep_normal_construct_nonrecord_certificate wfΣ Γ t A nA s
    i k u nargs md id cd declared noEta left)
    as (args & mdL & idL & cdL & TL & reduced & declaredL & formsL & typedL).
  destruct (deep_normal_construct_nonrecord_certificate wfΣ Δ v B mA s'
    i k' u' margs md id cd' declared' noEta right)
    as (args' & mdR & idR & cdR & TR & reduced' & declaredR & formsR & typedR).
  pose proof (normal_reduct_conversion bridge reduced reduced' converted) as headsConverted.
  pose proof (parameterized_constructor_tags_equal hNorm injective declared relevant
    indices fields finite noEta allowed headsConverted) as tags.
  subst k'.
  pose proof (parameterized_constructor_arguments_convert hNorm injective headInjective declared relevant
    indices fields finite noEta allowed headsConverted) as agreement.
  pose proof (constructor_args_walk hNorm injective declared headsConverted agreement) as walk.
  pose proof declared as dg. pose proof declaredL as dl. pose proof declaredR as dr.
  unshelve eapply declared_constructor_to_gen in dg, dl, dr; tea.
  destruct (declared_constructor_inj dg dl) as [<- [<- <-]].
  destruct (declared_constructor_inj dg dr) as [<- [<- <-]].
  pose proof (args_declarative_comparison_step termsComplete bridge walk formsL formsR
    ltac:(cbn [nf_size] in smaller; lia)) as argumentsEqual.
  pose proof (converted_constructor_instances wfΣ hNorm injective headsConverted) as instances.
  cbn [normal_form_eqb]. rw !eqb_refl argumentsEqual andb_true_r.
  now apply normal_instance_eqb_spec.
Qed.

(** Constructors with parameters but no fields compare by type injectivity
    and the recursive comparison of their parameter forms. *)
Theorem parameter_only_constructor_normal_forms_comparison_step
    (hNorm : DeepNormalizationIn Σ) (injective : Property1 Σ)
    {bound Γ Δ t v i k k' u u' nargs margs md id cd cd' A B nA mA s s' T} :
  term_comparison_below Σ bound -> normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, k) md id cd -> cd.(cstr_args) = [] ->
  declared_constructor Σ (i, k') md id cd' -> cd'.(cstr_args) = [] ->
  id.(ind_relevance) = Relevant ->
  assumption_context id.(ind_indices) ->
  (forall j branchDecl, nth_error id.(ind_ctors) j = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  deep_normal Σ Γ t (nfConstruct i k (normal_instance u) nargs) A nA s ->
  deep_normal Σ Δ v (nfConstruct i k' (normal_instance u') margs) B mA s' ->
  cumulSpec0 typing Σ Γ Conv t v T ->
  nf_size (nfConstruct i k (normal_instance u) nargs) <= bound ->
  normal_form_eqb Σ (nfConstruct i k (normal_instance u) nargs)
    (nfConstruct i k' (normal_instance u') margs) = true.
Proof.
  intros termsComplete bridge declared noFields declared' noFields' relevant indices fields
    finite noEta allowed left right converted smaller.
  destruct (deep_normal_construct_nonrecord_certificate wfΣ Γ t A nA s
    i k u nargs md id cd declared noEta left)
    as (args & mdL & idL & cdL & TL & reduced & declaredL & formsL & typedL).
  destruct (deep_normal_construct_nonrecord_certificate wfΣ Δ v B mA s'
    i k' u' margs md id cd' declared' noEta right)
    as (args' & mdR & idR & cdR & TR & reduced' & declaredR & formsR & typedR).
  pose proof (normal_reduct_conversion bridge reduced reduced' converted) as headsConverted.
  pose proof (parameterized_constructor_tags_equal hNorm injective declared relevant indices
    fields finite noEta allowed headsConverted) as tags.
  pose proof (constructor_parameter_only_arguments_convert hNorm injective declared noFields
    declared' noFields' headsConverted) as agreement.
  subst k'.
  pose proof (constructor_args_walk hNorm injective declared headsConverted agreement) as walk.
  pose proof declared as dg. pose proof declaredL as dl. pose proof declaredR as dr.
  unshelve eapply declared_constructor_to_gen in dg, dl, dr; tea.
  destruct (declared_constructor_inj dg dl) as [<- [<- <-]].
  destruct (declared_constructor_inj dg dr) as [<- [<- <-]].
  pose proof (args_declarative_comparison_step termsComplete bridge walk formsL formsR
    ltac:(cbn [nf_size] in smaller; lia)) as argumentsEqual.
  pose proof (converted_constructor_instances wfΣ hNorm injective headsConverted) as instances.
  cbn [normal_form_eqb]. rw !eqb_refl argumentsEqual andb_true_r.
  now apply normal_instance_eqb_spec.
Qed.

(** For nullary indexed families the discriminator completes comparison
    of arbitrary source terms; there are no field comparisons to recurse on. *)
Theorem indexed_nullary_constructor_normal_forms_comparison
    (hNorm : DeepNormalizationIn Σ) (injective : Property1 Σ)
    {Γ Δ t v i k k' u u' nargs margs md id cd cd' A B nA mA s s' T} :
  normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, k) md id cd ->
  declared_constructor Σ (i, k') md id cd' ->
  id.(ind_relevance) = Relevant ->
  md.(ind_params) = [] -> assumption_context id.(ind_indices) ->
  (forall j branchDecl, nth_error id.(ind_ctors) j = Some branchDecl ->
    branchDecl.(cstr_args) = []) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  deep_normal Σ Γ t (nfConstruct i k (normal_instance u) nargs) A nA s ->
  deep_normal Σ Δ v (nfConstruct i k' (normal_instance u') margs) B mA s' ->
  cumulSpec0 typing Σ Γ Conv t v T ->
  normal_form_eqb Σ (nfConstruct i k (normal_instance u) nargs)
    (nfConstruct i k' (normal_instance u') margs) = true.
Proof.
  intros bridge declared declared' relevant noParameters indices noFields finite noEta
    allowed left right converted.
  destruct (deep_normal_construct_nonrecord_certificate wfΣ Γ t A nA s
    i k u nargs md id cd declared noEta left)
    as (args & mdL & idL & cdL & TL & reduced & declaredL & formsL & typedL).
  destruct (deep_normal_construct_nonrecord_certificate wfΣ Δ v B mA s'
    i k' u' margs md id cd' declared' noEta right)
    as (args' & mdR & idR & cdR & TR & reduced' & declaredR & formsR & typedR).
  pose proof (normal_reduct_conversion bridge reduced reduced' converted) as headsConverted.
  assert (fields : forall j branchDecl, nth_error id.(ind_ctors) j = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)).
  { intros j branchDecl atBranch. rw (noFields j branchDecl atBranch). constructor. }
  pose proof (indexed_constructor_tags_equal hNorm injective declared relevant noParameters
    indices fields finite noEta allowed headsConverted) as tags.
  assert (emptyArgs : args = []).
  { pose proof (PCUICComputationalNormalSound.ComputationalSoundness.constructor_telescope_typing
      wfΣ declared typedL) as walk.
    pose proof (ctx_inst_length walk) as count.
    rw /cstr_telescope noParameters (noFields k cd (proj2 declared)) in count.
    cbn in count. destruct args; [reflexivity|discriminate]. }
  assert (emptyArgs' : args' = []).
  { pose proof (PCUICComputationalNormalSound.ComputationalSoundness.constructor_telescope_typing
      wfΣ declared' typedR) as walk.
    pose proof (ctx_inst_length walk) as count.
    rw /cstr_telescope noParameters (noFields k' cd' (proj2 declared')) in count.
    cbn in count. destruct args'; [reflexivity|discriminate]. }
  subst args args' k'.
  pose proof (deep_args_nil_form Σ Γ _ nargs formsL) as ->.
  pose proof (deep_args_nil_form Σ Δ _ margs formsR) as ->.
  pose proof (converted_constructor_instances wfΣ hNorm injective headsConverted) as instances.
  cbn [normal_form_eqb]. rw !eqb_refl andb_true_r.
  now apply normal_instance_eqb_spec.
Qed.

(** A constructor form cannot coincide with a neutral form when its indexed
    family admits the generated discriminator. *)
Theorem parameterized_constructor_neutral_normal_forms_no_confusion
    (hNorm : DeepNormalizationIn Σ) (injective : Property1 Σ)
    {Γ t v i k u nargs m md id cd A B nA mA s s' T} :
  declared_constructor Σ (i, k) md id cd ->
  id.(ind_relevance) = Relevant ->
  assumption_context id.(ind_indices) ->
  (forall j branchDecl, nth_error id.(ind_ctors) j = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  deep_normal Σ Γ t (nfConstruct i k (normal_instance u) nargs) A nA s ->
  neutral_nf m = true -> deep_normal Σ Γ v m B mA s' ->
  cumulSpec0 typing Σ Γ Conv t v T -> False.
Proof.
  intros declared relevant indices fields finite noEta allowed
    left neutralForm right converted.
  destruct (deep_normal_construct_nonrecord_certificate wfΣ Γ t A nA s
    i k u nargs md id cd declared noEta left)
    as (args & mdL & idL & cdL & TL & reduced & rest).
  destruct (deep_normal_neutral_reduction_certificate Σ _ _ _ _ _ _ neutralForm right)
    as (v' & T' & B' & mA' & sr & reduced' & neutral & rest').
  pose proof (normal_reduct_conversion
    (normal_ctx_bridge_refl (typing_wf_local (cumul_typing wfΣ _ _ _ _ _ converted).1))
    reduced reduced' converted) as headsConverted.
  exact (parameterized_constructor_neutral_distinct hNorm injective declared relevant
    indices fields finite noEta allowed headsConverted
    (normal_derivation_neutral_whne wfΣ neutral)).
Qed.

(** A constructor form cannot coincide with a neutral form when its indexed
    family admits the generated discriminator. *)
Theorem indexed_constructor_neutral_normal_forms_no_confusion
    (hNorm : DeepNormalizationIn Σ) (injective : Property1 Σ)
    {Γ t v i k u nargs m md id cd A B nA mA s s' T} :
  declared_constructor Σ (i, k) md id cd ->
  id.(ind_relevance) = Relevant ->
  md.(ind_params) = [] -> assumption_context id.(ind_indices) ->
  (forall j branchDecl, nth_error id.(ind_ctors) j = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  deep_normal Σ Γ t (nfConstruct i k (normal_instance u) nargs) A nA s ->
  neutral_nf m = true -> deep_normal Σ Γ v m B mA s' ->
  cumulSpec0 typing Σ Γ Conv t v T -> False.
Proof.
  intros declared relevant noParameters indices fields finite noEta allowed left neutralForm right converted.
  exact (parameterized_constructor_neutral_normal_forms_no_confusion hNorm injective declared relevant
    indices fields finite noEta allowed left neutralForm right converted).

Qed.

(** Finite constructor families exclude cofixpoint normal forms, without
    a case observer or an elimination-sort restriction. *)
Theorem finite_constructor_cofix_normal_forms_no_confusion
    (hNorm : DeepNormalizationIn Σ) (injective : Property1 Σ)
    {Γ Δ t v i k u nargs idx nds margs md id cd A B nA mA s s' T} :
  normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, k) md id cd ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  deep_normal Σ Γ t (nfConstruct i k (normal_instance u) nargs) A nA s ->
  deep_normal Σ Δ v (nfCoFix idx nds margs) B mA s' ->
  cumulSpec0 typing Σ Γ Conv t v T -> False.
Proof.
  intros bridge declared finite noEta left right converted.
  destruct (deep_normal_construct_nonrecord_certificate wfΣ Γ t A nA s
    i k u nargs md id cd declared noEta left)
    as (args & mdL & idL & cdL & TL & reduced & rest).
  destruct (deep_normal_cofix_certificate right)
    as (defs & decl & args' & R & TR & reduced' & rest').
  pose proof (normal_reduct_conversion bridge reduced reduced' converted) as headsConverted.
  exact (finite_constructor_not_cofix wfΣ hNorm injective declared finite headsConverted).
Qed.

(** At a positive type, an opaque cofixpoint cannot convert to a neutral
    head. This is the mixed-head branch of declarative injectivity. *)
Lemma converted_cofix_not_neutral
    (headInjective : DeclarativeNeutralInjectivity Σ)
    {Γ defs idx args u T} :
  declarative_positive_type Σ Γ T -> whne Σ Γ u ->
  cumulSpec0 typing Σ Γ Conv (mkApps (tCoFix defs idx) args) u T -> False.
Proof.
  intros positive neutral converted.
  destruct (declarative_cofix_spine_left
    (headInjective Γ _ _ _ positive (doh_cofix Σ Γ defs idx args)
      (doh_neutral Σ Γ u neutral) converted))
    as (defs' & args' & node & _). subst u.
  exact (whne_not_mkApps_cofix _ _ _ _ neutral).
Qed.

Theorem cofix_neutral_normal_forms_no_confusion
    (normalizes : DeepNormalizationIn Σ) (injective : Property1 Σ)
    (headInjective : DeclarativeNeutralInjectivity Σ)
    {Γ t u idx nds nargs m A B nA mA s s' T} :
  deep_normal Σ Γ t (nfCoFix idx nds nargs) A nA s ->
  neutral_nf m = true -> deep_normal Σ Γ u m B mA s' ->
  cumulSpec0 typing Σ Γ Conv t u T -> False.
Proof.
  intros left neutralForm right converted.
  unfold deep_normal in left. depelim left; try discriminate.
  pose proof (cofix_whnf_positive_type left3 e) as positive.
  destruct (deep_normal_whnf_cofix_shape left3)
    as (defs & decl & args & R & node & rest). subst t'.
  pose proof (normal_derivation_typing Σ (wfΣ := wfΣ) _ left3) as typed.
  destruct (deep_normal_neutral_reduction_certificate Σ _ _ _ _ _ _ neutralForm right)
    as (u' & T' & B' & mA' & sr & reduced & neutral & rest').
  pose proof (normal_reduct_conversion
    (normal_ctx_bridge_refl (typing_wf_local (cumul_typing wfΣ _ _ _ _ _ converted).1))
    left2 reduced converted) as headsConverted.
  destruct (conv_read_at_positive wfΣ normalizes injective headsConverted typed positive)
    as (P & positiveP & headsAtP).
  exact (converted_cofix_not_neutral headInjective positiveP
    (normal_derivation_neutral_whne wfΣ neutral) headsAtP).
Qed.

(** Function eta cannot change a cofixpoint form into a lambda form,
    even when the ambient contexts and assigned types differ. *)
Theorem cofix_lambda_normal_forms_no_confusion
    (normalizes : DeepNormalizationIn Σ) (typeInjective : Property1 Σ)
    {Γ Δ t u idx nds nargs r sa sb nD nC nf A B nA mA s s' T} :
  normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ t (nfCoFix idx nds nargs) A nA s ->
  deep_normal Σ Δ u (nfLambda r sa sb nD nC nf) B mA s' ->
  cumulSpec0 typing Σ Γ Conv t u T -> False.
Proof.
  intros bridge left right converted.
  destruct (cofix_positive_reduct left) as (t' & A' & reduced & positive & typedReduct).
  destruct (deep_normal_lambda_reduction_certificate Σ _ _ _ _ _ _ _ _ _ _ _ right)
    as (u' & B' & reduced' & form).
  destruct (deep_normal_whnf_lambda_inv Σ _ _ _ _ _ _ _ _ _ _ _ form)
    as (na & Dom & Cod & node & rest). subst B'.
  pose proof (normal_reduct_conversion bridge reduced reduced' converted) as headsConverted.
  destruct (conv_read_at_positive wfΣ normalizes typeInjective headsConverted typedReduct positive)
    as (P & positiveP & headsAtP).
  eapply (positive_type_not_product wfΣ normalizes typeInjective positiveP).
  - exact (cumul_typing wfΣ _ _ _ _ _ headsAtP).2.
  - exact (normal_ctx_bridge_typing wfΣ bridge (normal_derivation_typing Σ (wfΣ := wfΣ) _ form)).
Qed.

Lemma proof_form_type_irrelevant {Γ t p A nA s} :
  deep_normal Σ Γ t (nfProof p) A nA s -> is_irrelevant typing Σ Γ A.
Proof.
  intro cert. unfold deep_normal in cert. depelim cert.
  - unfold deep_normal_whnf in cert3. depelim cert3; try discriminate.
    match goal with
    | H : certified_derivation Σ (nj_neutral _ _ (nfProof _) _ _) |- _ =>
      pose proof (normal_derivation_neutral_nf Σ _ H) as impossible;
      discriminate impossible
    end.
  - exists sSProp. split; [exact (deep_type_has_type Σ _ _ _ _ cert)|reflexivity].
Qed.

(** Proof erasure cannot identify a cofixpoint form with a proof form.
    Relevance is recovered from the certificates and transported through
    the ambient context bridge and the root conversion. *)
Theorem cofix_proof_normal_forms_no_confusion
    (normalizes : DeepNormalizationIn Σ) (typeInjective : Property1 Σ)
    {Γ Δ t u idx nds nargs p A B nA mA s s' T} :
  normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ t (nfCoFix idx nds nargs) A nA s ->
  deep_normal Σ Δ u (nfProof p) B mA s' ->
  cumulSpec0 typing Σ Γ Conv t u T -> False.
Proof.
  intros bridge left right converted.
  destruct (cofix_positive_reduct left) as (t' & A' & reduced & positive & typedReduct).
  destruct (normal_derivation_atom_sound wfΣ _ reduced) as [typed reduction].
  destruct (conv_read_at_positive wfΣ normalizes typeInjective converted typed positive)
    as (P & positiveP & convertedAtPositive).
  pose proof (normal_ctx_bridge_typing wfΣ bridge
    (deep_normal_soundness Σ (wfΣ := wfΣ) _ _ _ _ _ _ right)) as rightTyped.
  destruct (proof_form_type_irrelevant right) as [sp [sorted irrelevant]].
  eapply (positive_type_not_irrelevant wfΣ typeInjective normalizes positiveP).
  - exact (cumul_typing wfΣ _ _ _ _ _ convertedAtPositive).2.
  - exact rightTyped.
  - exists sp. split; [exact (normal_ctx_bridge_typing wfΣ bridge sorted)|exact irrelevant].
Qed.

(** Ordinary neutral applications compare their heads and arguments
    across the ambient context bridge. Nodes record their heads' product
    annotations: equal heads record convertible products, whose domains and
    codomains then compare by type-constructor injectivity. *)
Theorem neutral_app_declarative_comparison_step
    (normalizes : DeepNormalizationIn Σ) (typeInjective : Property1 Σ)
    (narrowing : ConversionNarrowing Σ)
    {bound Γ Δ na sa sb Dom Cod f a u n m A B s s'} :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  neutral_comparison_below Σ bound -> normal_ctx_bridge Σ Γ Δ ->
  isFixApp f = false ->
  declarative_neutral_agree Σ Γ (tApp na sa sb Dom Cod f a) u ->
  deep_neutral Σ Γ (tApp na sa sb Dom Cod f a) n A s ->
  deep_neutral Σ Δ u m B s' -> nf_size n <= bound ->
  normal_form_eqb Σ n m = true.
Proof.
  intros typesComplete termsComplete neutralsComplete bridge ordinary
    agreement left right smaller.
  destruct (declarative_neutral_app_left agreement)
    as (na' & sa' & sb' & Dom' & Cod' & g & b & node & names & domSort & codSort &
      domains & codomains & functions & arguments & heads).
  subst u.
  assert (ordinary' : isFixApp g = false).
  { rw -(declarative_neutral_fix_head_agreement heads). exact ordinary. }
  destruct (normal_derivation_neutral_app_form _ left ordinary)
    as (r & sr & tr & nf & nD & nC & narg & shape).
  destruct (normal_derivation_neutral_app_form _ right ordinary')
    as (r' & sr' & tr' & mf & mD & mC & marg & shape').
  subst n m.
  pose proof left as left0. pose proof right as right0.
  destruct (normal_derivation_neutral_app_inv (wfΣ := wfΣ) left0)
    as (na0 & sA0 & sB0 & Dom0 & Cod0 & f0 & a0 & hn0 & hA0 & hB0 & hS0 & nAa0 & narg0 & nA0 &
        node & _ & _ & _ & _ & _ & _ & _ & _ & _ & head & _ & _ & _ & _ & arg & _).
  destruct (normal_derivation_neutral_app_inv (wfΣ := wfΣ) right0)
    as (na1 & sA1 & sB1 & Dom1 & Cod1 & g0 & b0 & hn1 & hA1 & hB1 & hS1 & nAa1 & narg1 & nA1 &
        node' & _ & _ & _ & _ & _ & _ & _ & _ & _ & head' & _ & _ & _ & _ & arg' & _).
  injection node as -> -> -> -> -> -> ->.
  injection node' as -> -> -> -> -> -> ->.
  cbn [nf_size] in smaller.
  assert (headEqual : normal_form_eqb Σ nf mf = true).
  { eapply neutralsComplete; [lia|exact bridge|exact head|exact head'|exact heads]. }
  assert (argumentEqual : normal_form_eqb Σ narg marg = true).
  { eapply termsComplete;
      [lia|exact bridge|exact arg|exact arg'|exact arguments|eexists; exact domains]. }
  eapply (neutral_app_certificate_comparison_bridge wfΣ normalizes typeInjective narrowing
    Γ Δ); [exact bridge|exact left|exact right|exact headEqual|exact argumentEqual| |].
  - intros X X' sx sx' R typeLeft typeRight conv.
    eapply typesComplete; [lia|exact bridge|exact typeLeft|exact typeRight|exact conv].
  - intros Θ Θ' Y Y' sy sy' R extended typeLeft typeRight conv.
    eapply typesComplete; [lia|exact extended|exact typeLeft|exact typeRight|exact conv].
Qed.


(** Projection comparison follows its neutral scrutinee certificate rather
    than normalizing that record value through eta expansion. *)
Theorem neutral_proj_declarative_comparison_step
    {bound Γ Δ p u params s c y n m A B sx sy} :
  term_comparison_below Σ bound -> neutral_comparison_below Σ bound ->
  normal_ctx_bridge Σ Γ Δ ->
  declarative_neutral_agree Σ Γ (tProj p u params s c) y ->
  deep_neutral Σ Γ (tProj p u params s c) n A sx ->
  deep_neutral Σ Δ y m B sy -> nf_size n <= bound ->
  normal_form_eqb Σ n m = true.
Proof.
  intros termsComplete neutralsComplete bridge agreement left right smaller.
  destruct (declarative_neutral_proj_left agreement)
    as (u' & params' & s' & c' & md0 & id0 & cd0 & pd0 & node & declaration &
      sorts & instances & parameters & scrutinees).
  subst y.
  pose proof (declarative_neutral_proj_head_agreement agreement) as heads.
  destruct (normal_derivation_neutral_proj_form _ left) as (np & nc & shape).
  destruct (normal_derivation_neutral_proj_form _ right) as (mp & mc & shape').
  subst n m.
  destruct (normal_derivation_neutral_proj_inv left)
    as (u0 & params0 & c0 & md & id & cd & pd & sr & nI & nfield & Tc & src &
      node & inst & declared & len & ind & param & ct & scrut & field & sort).
  destruct (normal_derivation_neutral_proj_inv right)
    as (u1 & params1 & c1 & md' & id' & cd' & pd' & sr' & nI' & nfield' & Tc' & src' &
      node' & inst' & declared' & len' & ind' & param' & ct' & scrut' & field' & sort').
  noconf node. noconf node'.
  pose proof declaration as dg. pose proof declared as dl. pose proof declared' as dr.
  unshelve eapply declared_projection_to_gen in dg, dl, dr; tea.
  destruct (declared_projection_inj dg dl) as [<- [<- [<- <-]]].
  destruct (declared_projection_inj dg dr) as [<- [<- [<- <-]]].
  pose proof (params_args_walk (typing_wf_local ct) (proj1 (proj1 declaration))
    (annotated_scrutinee_instance (wfΣ := wfΣ) (proj1 (proj1 declaration)) ct)
    (annotated_scrutinee_instance (wfΣ := wfΣ) (proj1 (proj1 declaration)) ct')
    instances parameters) as walk.
  pose proof (args_declarative_comparison_step termsComplete bridge
    walk param param'
    ltac:(cbn [nf_size] in smaller; lia)) as parametersEqual.
  assert (scrutineeEqual : normal_form_eqb Σ nc mc = true).
  { eapply neutralsComplete;
      [cbn [nf_size] in smaller; lia|exact bridge|exact scrut|exact scrut'|exact heads]. }
  assert (instancesEqual : normal_form_eqb Σ (normal_instance u) (normal_instance u') = true).
  { now apply normal_instance_eqb_spec. }
  assert (sortsEqual : normal_sort_eqb Σ s s' = true).
  { now apply normal_sort_eqb_spec. }
  cbn [normal_form_eqb]. now rw eqb_refl instancesEqual parametersEqual sortsEqual scrutineeEqual.
Qed.

(** Stuck fixpoint applications use the declaration and annotation
    conversions recovered from declarative agreement of their sources. *)
Theorem neutral_fix_spine_declarative_comparison_step
    (injective : Property1 Σ) {bound Γ Δ defs defs' idx args args' n m A B s s'} :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  normal_ctx_bridge Σ Γ Δ ->
  declarative_neutral_agree Σ Γ
    (mkApps (tFix defs idx) args) (mkApps (tFix defs' idx) args') ->
  deep_neutral Σ Γ (mkApps (tFix defs idx) args) n A s ->
  deep_neutral Σ Δ (mkApps (tFix defs' idx) args') m B s' ->
  nf_size n <= bound -> normal_form_eqb Σ n m = true.
Proof.
  intros typesComplete termsComplete bridge agreement left right smaller.
  destruct (declarative_fix_spine_agreement agreement) as [blocks spines].
  destruct (normal_derivation_neutral_fix_form _ left defs idx args eq_refl)
    as (nds & nargs & shape).
  destruct (normal_derivation_neutral_fix_form _ right defs' idx args' eq_refl)
    as (mds & margs & shape').
  subst n m.
  destruct (normal_derivation_neutral_fix_inv wfΣ left)
    as (mf & decl & ar & T & node & declared & retype & wfΓ & guard & types & bodies & check & obligations & block & spine).
  destruct (normal_derivation_neutral_fix_inv wfΣ right)
    as (mf' & decl' & ar' & T' & node' & declared' & retype' & wfΓ' & guard' & types' & bodies' & check' & obligations' & block' & spine').
  apply mkApps_notApp_inj in node as [head arguments]; [|reflexivity|reflexivity].
  apply mkApps_notApp_inj in node' as [head' arguments']; [|reflexivity|reflexivity].
  noconf head. noconf head'. subst ar ar'.
  pose proof (wf_local_fix_context wfΓ bodies) as wfLeft.
  pose proof (wf_local_fix_context wfΓ' bodies') as wfRight.
  pose proof (mfix_declarative_comparison_step typesComplete termsComplete
    bridge wfLeft wfRight blocks block block'
    ltac:(cbn [nf_size] in smaller; lia)) as blocksEqual.
  pose proof (spine_declarative_comparison_step injective typesComplete termsComplete
    bridge spines (mfix_declared_types_conv blocks declared declared') spine spine'
    ltac:(cbn [nf_size] in smaller; lia)) as argumentsEqual.
  cbn [normal_form_eqb]. now rw eqb_refl blocksEqual argumentsEqual.
Qed.


(** Source agreement determines the target fixpoint head and its index;
    no shape restriction is needed on the right source or normal form. *)
Theorem neutral_fix_declarative_comparison_step
    (injective : Property1 Σ) {bound Γ Δ defs idx args u n m A B s s'} :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  normal_ctx_bridge Σ Γ Δ ->
  declarative_neutral_agree Σ Γ (mkApps (tFix defs idx) args) u ->
  deep_neutral Σ Γ (mkApps (tFix defs idx) args) n A s ->
  deep_neutral Σ Δ u m B s' ->
  nf_size n <= bound -> normal_form_eqb Σ n m = true.
Proof.
  intros typesComplete termsComplete bridge agreement left right smaller.
  destruct (declarative_fix_spine_left agreement)
    as (defs' & args' & shape & blocks & spines).
  subst u.
  exact (neutral_fix_spine_declarative_comparison_step injective
    typesComplete termsComplete bridge agreement left right smaller).
Qed.


Lemma declarative_vdef_context_bridge {Γ Δ na na' s s' b b' A A'} :
  normal_ctx_bridge Σ Γ Δ ->
  wf_local Σ (Γ ,, vdef na s b A) ->
  wf_local Σ (Δ ,, vdef na' s' b' A') ->
  eq_binder_annot na na' ->
  cumulSpec0 typing Σ Γ Conv A A' (tSort s) ->
  cumulSpec0 typing Σ Γ Conv b b' A ->
  normal_sort_eqb Σ s s' = true ->
  normal_ctx_bridge Σ (Γ ,, vdef na s b A) (Δ ,, vdef na' s' b' A').
Proof.
  intros [Ξ [move [data wfΞ]]] wfLeft wfRight names types bodies sorts.
  exists (Ξ ,, vdef na' s b' A').
  exact (normal_ctx_bridge_vdef_at wfΣ move data wfΞ wfLeft wfRight
    names types bodies sorts).
Qed.

(** Each declaration is compared under the bridge for its tail. Conversion
    of the source declarations also extends that bridge independently of
    the normal-form comparisons. *)
Theorem context_declarative_comparison_step
    {bound Γ Δ Θ Θ' n m} :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  normal_ctx_bridge Σ Γ Δ ->
  context_declarative_agreement Σ Γ Θ Θ' ->
  wf_local Σ (Γ ,,, Θ) -> wf_local Σ (Δ ,,, Θ') ->
  deep_context Σ Γ Θ n -> deep_context Σ Δ Θ' m ->
  nf_size n <= bound ->
  normal_form_eqb Σ n m = true ×
    normal_ctx_bridge Σ (Γ ,,, Θ) (Δ ,,, Θ').
Proof.
  intros typesComplete termsComplete bridge agreement.
  unfold context_declarative_agreement in agreement.
  induction agreement in n, m |- *; intros wfLeft wfRight left right smaller.
  - unfold deep_context in left, right. depelim left. depelim right.
    exact (normal_form_eqb_refl _ _, bridge).
  - depelim p.
    + unfold deep_context in left, right. depelim left. depelim right.
      destruct (IHagreement _ _
        (typing_wf_local (deep_type_has_type Σ _ _ _ _ left2))
        (typing_wf_local (deep_type_has_type Σ _ _ _ _ right2))
        left1 right1 ltac:(cbn [nf_size] in smaller; lia))
        as [tailEqual extended].
      assert (typeEqual : normal_form_eqb Σ nA nA0 = true).
      { eapply typesComplete;
          [cbn [nf_size] in smaller; lia|exact extended|exact left2|exact right2|exact eqt]. }
      assert (sortsEqual : normal_sort_eqb Σ s s' = true).
      { now apply normal_sort_eqb_spec. }
      split.
      * cbn [normal_form_eqb]. unfold eq_binder_annot in eqna.
        now rw eqna eqb_refl sortsEqual typeEqual tailEqual.
      * exact (normal_ctx_bridge_vass wfΣ extended wfLeft wfRight
          eqna eqt sortsEqual).
    + unfold deep_context in left, right. depelim left. depelim right.
      destruct (IHagreement _ _
        (typing_wf_local (deep_type_has_type Σ _ _ _ _ left2))
        (typing_wf_local (deep_type_has_type Σ _ _ _ _ right2))
        left1 right1 ltac:(cbn [nf_size] in smaller; lia))
        as [tailEqual extended].
      assert (typeEqual : normal_form_eqb Σ nA nA0 = true).
      { eapply typesComplete;
          [cbn [nf_size] in smaller; lia|exact extended|exact left2|exact right2|exact eqt]. }
      assert (bodyEqual : normal_form_eqb Σ nb nb0 = true).
      { eapply termsComplete;
          [cbn [nf_size] in smaller; lia|exact extended|exact left3|exact right3|exact eqb|eexists; exact eqt]. }
      assert (sortsEqual : normal_sort_eqb Σ s s' = true).
      { now apply normal_sort_eqb_spec. }
      split.
      * cbn [normal_form_eqb]. unfold eq_binder_annot in eqna.
        now rw eqna eqb_refl sortsEqual typeEqual bodyEqual tailEqual.
      * exact (declarative_vdef_context_bridge extended wfLeft wfRight
          eqna eqt eqb sortsEqual).
Qed.


Corollary context_conversion_comparison_step
    {bound Γ Δ Θ Θ' n m} :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  normal_ctx_bridge Σ Γ Δ ->
  conv_ctx Σ (Γ ,,, Θ) (Γ ,,, Θ') ->
  wf_local Σ (Γ ,,, Θ) -> wf_local Σ (Δ ,,, Θ') ->
  deep_context Σ Γ Θ n -> deep_context Σ Δ Θ' m ->
  nf_size n <= bound ->
  normal_form_eqb Σ n m = true ×
    normal_ctx_bridge Σ (Γ ,,, Θ) (Δ ,,, Θ').
Proof.
  intros typesComplete termsComplete bridge converted.
  exact (context_declarative_comparison_step typesComplete termsComplete
    bridge (context_declarative_agreement_of_conv_ctx converted)).
Qed.


(** The result types of two cases, compared without relating the two
    predicate sorts: the comparison lands at a common upper sort. *)
Lemma case_result_type_conv_sorts
    (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ) {Γ ci p p' c c' indices indices' ps ps' md id
    sind sind' Ξ} :
  let predctx := case_predicate_context ci.(ci_ind) md id p in
  let predctx' := case_predicate_context ci.(ci_ind) md id p' in
  declared_inductive Σ ci.(ci_ind) md id ->
  Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id
    indices predctx ->
  Σ ;;; Γ |- c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ->
  Σ ;;; Γ ,,, predctx' |- p'.(preturn) : tSort ps' ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' ps' md id
    indices' predctx' ->
  Σ ;;; Γ |- c' : tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ indices') ->
  context_subst predctx (indices ++ [c]) (c :: sind) ->
  context_subst predctx' (indices' ++ [c']) (c' :: sind') ->
  conv_subslet2 (Σ := Σ) Γ (c :: sind) (c' :: sind') predctx Ξ ->
  Σ ;;; Γ ,,, Ξ |- p'.(preturn) : tSort ps' ->
  cumul_ctx Σ (Γ ,,, Ξ) (Γ ,,, predctx) ->
  cumul_ctx Σ (Γ ,,, predctx) (Γ ,,, Ξ) ->
  cumulSpec0 typing Σ (Γ ,,, predctx) Conv p.(preturn) p'.(preturn) (tSort ps) ->
  ∑ S, cumulSpec0 typing Σ Γ Conv
    (case_type predctx p indices c) (case_type predctx' p' indices' c')
    (tSort S).
Proof.
  intros predctx predctx' hd hret hside hc hret' hside' hc' hτ hτ' hsub
    hretΞ hcc hcc2 cret.
  pose proof (hw := typing_wf_local hc).
  pose proof (hcl := wf_local_closed_context hw).
  pose proof (hwΔ := typing_wf_local hret).
  pose proof (hwΔ' := typing_wf_local hretΞ).
  pose proof (cL := PCUICAnnotatedBeta.case_type_beta (wfΣ := wfΣ) hd hret hside hc hτ).
  pose proof (cR := PCUICAnnotatedBeta.case_type_beta (wfΣ := wfΣ) hd hret' hside' hc' hτ').
  assert (hret'L : Σ ;;; Γ ,,, predctx |- p'.(preturn) : tSort ps').
  { exact (context_cumulativity_typing hcc2 hwΔ hretΞ). }
  pose proof (c3a := conv_subslet_subst_conv hw hwΔ
    (conv_subslet2_left hsub) cret).
  pose proof (c3b := typing_subst_congr_list2 hw hwΔ' hcc hsub hret'L).
  cbn in c3a, c3b.
  assert (left : cumulSpec0 typing Σ Γ Conv (case_type predctx p indices c)
    (subst0 (c :: sind) p'.(preturn)) (tSort ps)).
  { eapply cumul_Trans; [exact hcl|exact cL|exact c3a]. }
  assert (right : cumulSpec0 typing Σ Γ Conv (subst0 (c :: sind) p'.(preturn))
    (case_type predctx' p' indices' c') (tSort ps')).
  { eapply cumul_Trans; [exact hcl|exact c3b|]. now apply cumul_Sym. }
  exact (cumul_trans_at_sorts wfΣ hNorm hInj left right).
Qed.

Lemma conv_ctx_weaken_lift {Γ Θ Δ Δ'} :
  wf_local Σ (Γ ,,, Θ) -> #|Δ| = #|Δ'| ->
  conv_ctx Σ (Γ ,,, Δ) (Γ ,,, Δ') ->
  conv_ctx Σ (Γ ,,, Θ ,,, lift_context #|Θ| 0 Δ) (Γ ,,, Θ ,,, lift_context #|Θ| 0 Δ').
Proof.
  intros wfΘ lengths converted.
  unfold cumul_ctx_pb, cumul_pb_context in converted |- *.
  destruct (All2_fold_app_inv_l Γ Γ Δ Δ' eq_refl converted) as [_ extension].
  clear converted lengths.
  induction extension as [|D D' d d' extension IH hd].
  - rw /lift_context /fold_context_k /=. exact (cumul_ctx_pb_refl wfΘ).
  - pose proof (All2_fold_length extension) as len.
    rw !lift_context_snoc. constructor; [exact IH|].
    unfold cumul_pb_decls in hd |- *.
    destruct hd as [na na' t t' s s' eqna eqs [eqt typed]
                   |na na' b t b' t' s s' eqna eqs [eqb typedb] [eqt typed]];
      cbn; constructor; try assumption.
    all: rw -len Nat.add_0_r.
    1: split; [exact (weakening_cumulSpec0 (wfΣ := wfΣ) (Γ' := d) wfΘ (typing_closed_context typed) eqt)
               |exact (weakening_typing (wfΣ := wfΣ) (Γ' := d) wfΘ typed)].
    1: split; [exact (weakening_cumulSpec0 (wfΣ := wfΣ) (Γ' := d) wfΘ (typing_closed_context typedb) eqb)
               |exact (weakening_typing (wfΣ := wfΣ) (Γ' := d) wfΘ typedb)].
    1: split; [exact (weakening_cumulSpec0 (wfΣ := wfΣ) (Γ' := d) wfΘ (typing_closed_context typed) eqt)
               |exact (weakening_typing (wfΣ := wfΣ) (Γ' := d) wfΘ typed)].
Qed.

(** The assigned types of a constructor's branch in two cases, compared at
    a common upper sort: each is the result type of a case on the lifted
    predicate at the constructor applied to its fields. *)
Lemma branch_type_conv_sorts
    (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ)
    {Γ ci md id cd k p p' ps ps' br br'} :
  let predctx := case_predicate_context ci.(ci_ind) md id p in
  let predctx' := case_predicate_context ci.(ci_ind) md id p' in
  let Θ := case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd in
  let Θ' := case_branch_context ci.(ci_ind) md p' (forget_types br'.(bcontext)) cd in
  declared_constructor Σ (ci.(ci_ind), k) md id cd ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id
    p.(pindices) predctx ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' ps' md id
    p'.(pindices) predctx' ->
  Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
  Σ ;;; Γ ,,, predctx' |- p'.(preturn) : tSort ps' ->
  cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst) ->
  cumul_ctx_inst (fun Ξ t u T => cumulSpec0 typing Σ Ξ Conv t u T) Γ
    (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
    (List.rev (ind_telescope md id p.(puinst))) ->
  conv_ctx Σ (Γ ,,, predctx) (Γ ,,, predctx') ->
  cumulSpec0 typing Σ (Γ ,,, predctx) Conv p.(preturn) p'.(preturn) (tSort ps) ->
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd) ->
  eq_context_upto_names br'.(bcontext) (cstr_branch_context ci.(ci_ind) md cd) ->
  wf_local Σ (Γ ,,, Θ) -> wf_local Σ (Γ ,,, Θ') ->
  conv_ctx Σ (Γ ,,, Θ) (Γ ,,, Θ') ->
  ∑ S, cumulSpec0 typing Σ (Γ ,,, Θ) Conv
    (case_branch_type ci.(ci_ind) md id p br (case_motive predctx p) k cd).2
    (case_branch_type ci.(ci_ind) md id p' br' (case_motive predctx' p') k cd).2
    (tSort S).
Proof.
  intros predctx predctx' Θ Θ' declared side side' returnL returnR instances
    arguments predicates returns alpha alpha' wfΘ wfΘ' branches.
  pose proof (typing_wf_local returnL) as wfPredctx.
  pose proof (typing_wf_local returnR) as wfPredctx'.
  pose proof (All_local_env_app_inv wfPredctx).1 as wfΓ.
  pose proof (proj1 declared : declared_inductive Σ ci.(ci_ind) md id) as declaredInd.
  destruct side as [npars wfPred cons wfPctx cache allowed relevance indInst
    notCofinite noEta indicesEq sortEq].
  destruct side' as [npars' wfPred' cons' wfPctx' cache' allowed' relevance' indInst'
    notCofinite' noEta' indicesEq' sortEq'].
  assert (lengthΘ : #|Θ| = #|cd.(cstr_args)|).
  { unfold Θ. rw (case_branch_context_eq alpha).
    unfold inst_case_branch_context. rw inst_case_context_length.
    pose proof (All2_length alpha) as lengths. rw cstr_branch_context_length in lengths.
    exact lengths. }
  assert (lengthΘ' : #|Θ'| = #|cd.(cstr_args)|).
  { unfold Θ'. rw (case_branch_context_eq alpha').
    unfold inst_case_branch_context. rw inst_case_context_length.
    pose proof (All2_length alpha') as lengths. rw cstr_branch_context_length in lengths.
    exact lengths. }
  (* the parameter walks *)
  assert (parameters : forall q, ctx_inst (typing Σ) Γ (q.(pparams) ++ q.(pindices))
      (List.rev (ind_telescope md id q.(puinst))) -> #|q.(pparams)| = context_assumptions md.(ind_params) ->
      ctx_inst (typing Σ) Γ q.(pparams) (List.rev md.(ind_params)@[q.(puinst)])).
  { intros q walk count.
    unfold ind_telescope in walk. rw subst_instance_app_ctx /app_context rev_app_distr in walk.
    destruct (ctx_inst_app_inv walk) as [parameterWalk _].
    rw context_assumptions_rev context_assumptions_subst_instance -count in parameterWalk.
    rw (firstn_app_left _ _ _ eq_refl) in parameterWalk.
    exact parameterWalk. }
  assert (count : #|p.(pparams)| = context_assumptions md.(ind_params)).
  { rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 declaredInd)). exact (proj1 wfPred). }
  assert (count' : #|p'.(pparams)| = context_assumptions md.(ind_params)).
  { rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 declaredInd)). exact (proj1 wfPred'). }
  pose proof (declared_observer_constructor_with_lets wfΓ declared cons (parameters p indInst count)) as consL0.
  pose proof (declared_observer_constructor_with_lets wfΓ declared cons' (parameters p' indInst' count')) as consR0.
  assert (alphaΘ : eq_context_upto_names
    (Γ ,,, inst_case_context p.(pparams) p.(puinst) (cstr_branch_context ci md cd)) (Γ ,,, Θ)).
  { unfold Θ. rw (case_branch_context_eq alpha). apply All2_app; [|apply eq_context_upto_names_refl].
    apply inst_case_context_alpha. exact (eq_context_upto_names_sym alpha). }
  assert (alphaΘ' : eq_context_upto_names
    (Γ ,,, inst_case_context p'.(pparams) p'.(puinst) (cstr_branch_context ci md cd)) (Γ ,,, Θ')).
  { unfold Θ'. rw (case_branch_context_eq alpha'). apply All2_app; [|apply eq_context_upto_names_refl].
    apply inst_case_context_alpha. exact (eq_context_upto_names_sym alpha'). }
  pose proof (PCUICProofSubstitution.typing_alpha_context alphaΘ wfΘ consL0) as consL.
  pose proof (PCUICProofSubstitution.typing_alpha_context alphaΘ' wfΘ' consR0) as consR1.
  pose proof (context_conversion_typing branches wfΘ consR1) as consR.
  clear consL0 consR0 consR1.
  set (n := #|cd.(cstr_args)|) in *.
  set (idxL := map (subst (List.rev p.(pparams)) n)
    (map (expand_lets_k md.(ind_params)@[p.(puinst)] n) cd.(cstr_indices)@[p.(puinst)])) in consL.
  set (idxR := map (subst (List.rev p'.(pparams)) n)
    (map (expand_lets_k md.(ind_params)@[p'.(puinst)] n) cd.(cstr_indices)@[p'.(puinst)])) in consR.
  set (pl := mk_predicate (map (lift0 n) p.(pparams)) idxL p.(psort) p.(puinst) p.(pcontext)
    (lift n #|predctx| p.(preturn))).
  set (pr := mk_predicate (map (lift0 n) p'.(pparams)) idxR p'.(psort) p'.(puinst) p'.(pcontext)
    (lift n #|predctx'| p'.(preturn))).
  assert (predicateContext : case_predicate_context ci md id pl = lift_context n 0 predctx).
  { rw -PCUICWeakeningConv.rename_context_lift_context. unfold predctx.
    rw (rename_case_predicate_context (wfΣ := wfΣ) declaredInd wfPred).
    unfold case_predicate_context, rename_predicate, pl; cbn.
    assert (E : forall l, map (lift0 n) l = map (rename (lift_renaming n 0)) l)
      by (intro l; apply map_ext; intro t; now rw lift_rename).
    now rw E. }
  assert (predicateContext' : case_predicate_context ci md id pr = lift_context n 0 predctx').
  { rw -PCUICWeakeningConv.rename_context_lift_context. unfold predctx'.
    rw (rename_case_predicate_context (wfΣ := wfΣ) declaredInd wfPred').
    unfold case_predicate_context, rename_predicate, pr; cbn.
    assert (E : forall l, map (lift0 n) l = map (rename (lift_renaming n 0)) l)
      by (intro l; apply map_ext; intro t; now rw lift_rename).
    now rw E. }
  assert (branchType : (case_branch_type ci md id p br (case_motive predctx p) k cd).2 =
    case_type (lift_context n 0 predctx) pl idxL
      (tConstruct ci k p.(puinst) (map (lift0 n) p.(pparams) ++ to_extended_list cd.(cstr_args)))).
  { unfold case_branch_type, case_branch_type_gen, case_type, case_motive.
    cbn -[lift_context app_spine]. rw lift_it_mkLambda_or_LetIn. cbn -[lift_context app_spine].
    rw Nat.add_0_r. reflexivity. }
  assert (branchType' : (case_branch_type ci md id p' br' (case_motive predctx' p') k cd).2 =
    case_type (lift_context n 0 predctx') pr idxR
      (tConstruct ci k p'.(puinst) (map (lift0 n) p'.(pparams) ++ to_extended_list cd.(cstr_args)))).
  { unfold case_branch_type, case_branch_type_gen, case_type, case_motive.
    cbn -[lift_context app_spine]. rw lift_it_mkLambda_or_LetIn. cbn -[lift_context app_spine].
    rw Nat.add_0_r. reflexivity. }
  rw branchType branchType' -predicateContext -predicateContext'.
  assert (sideL : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ (Γ ,,, Θ) ci pl ps md id
      pl.(pindices) (case_predicate_context ci md id pl)).
  { constructor; try assumption; try reflexivity.
    - unfold pl, wf_predicate, wf_predicate_gen; cbn -[ind_predicate_context].
      destruct wfPred as [c nm]. split; [now rw length_map|exact nm].
    - rw predicateContext -lengthΘ. exact (weakening_wf_local (wfΣ := wfΣ) wfPctx wfΘ).
    - exact (declared_observer_inductive_walk declaredInd consL). }
  assert (sideR : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ (Γ ,,, Θ) ci pr ps' md id
      pr.(pindices) (case_predicate_context ci md id pr)).
  { constructor; try assumption; try reflexivity.
    - unfold pr, wf_predicate, wf_predicate_gen; cbn -[ind_predicate_context].
      destruct wfPred' as [c nm]. split; [now rw length_map|exact nm].
    - rw predicateContext' -lengthΘ. exact (weakening_wf_local (wfΣ := wfΣ) wfPctx' wfΘ).
    - exact (declared_observer_inductive_walk declaredInd consR). }
  assert (returnL' : Σ ;;; Γ ,,, Θ ,,, case_predicate_context ci md id pl |- pl.(preturn) : tSort ps).
  { rw predicateContext. cbn [preturn pl]. rw -lengthΘ.
    exact (weakening_typing (wfΣ := wfΣ) (Γ' := predctx) wfΘ returnL). }
  assert (returnR' : Σ ;;; Γ ,,, Θ ,,, case_predicate_context ci md id pr |- pr.(preturn) : tSort ps').
  { rw predicateContext'. cbn [preturn pr]. rw -lengthΘ.
    exact (weakening_typing (wfΣ := wfΣ) (Γ' := predctx') wfΘ returnR). }
  (* the two inductive types, weakened into the branch context *)
  assert (indConv : cumulSpec0 typing Σ Γ Conv
    (tInd ci p.(puinst) (p.(pparams) ++ p.(pindices)))
    (tInd ci p'.(puinst) (p'.(pparams) ++ p'.(pindices))) (tSort id.(ind_sort)@[p.(puinst)])).
  { eapply cumul_Ind; eassumption. }
  pose proof (weakening_cumulSpec0 (wfΣ := wfΣ) (Γ' := []) wfΘ (wf_local_closed_context wfΓ) indConv)
    as indConvΘ.
  cbn in indConvΘ. rw !map_app lengthΘ in indConvΘ.
  pose proof (cumul_typing wfΣ _ _ _ _ _ indConvΘ) as [indL indR].
  destruct (property1_ind_injective hInj _ _ _ _ _ _ _ _ _ indL indR indConvΘ)
    as (md0 & id0 & declared0 & _ & _ & _ & weakArgs).
  pose proof declared0 as d0. pose proof declaredInd as d1.
  unshelve eapply declared_inductive_to_gen in d0, d1; tea.
  destruct (declared_inductive_inj d0 d1) as [<- <-]. clear d0 d1.
  unfold ind_telescope in weakArgs. rw subst_instance_app_ctx /app_context rev_app_distr in weakArgs.
  assert (h1 : #|map (lift0 n) p.(pparams)| = context_assumptions (List.rev md.(ind_params)@[p.(puinst)]))
    by (rw length_map context_assumptions_rev context_assumptions_subst_instance; lia).
  assert (h2 : #|map (lift0 n) p'.(pparams)| = #|map (lift0 n) p.(pparams)|)
    by (rw !length_map; lia).
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.cumul_ctx_inst_app_left
    (List.rev md.(ind_params)@[p.(puinst)]) _ _ _ _ _ h1 h2 weakArgs) as weakParams.
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.constructor_telescope_typing wfΣ declared consL) as cstrWalk.
  unfold cstr_telescope in cstrWalk. rw /app_context rev_app_distr in cstrWalk.
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.cumul_ctx_inst_app_refl (Σ := Σ)
    (R' := fun Ξ t u T => cumulSpec0 typing Σ Ξ Conv t u T)
    (fun t u A h => h) (fun t A h => ltac:(now apply cumul_Refl)) _ _ _ _ _ weakParams cstrWalk) as cstrArgs.
  assert (cstrConv : cumulSpec0 typing Σ (Γ ,,, Θ) Conv
    (tConstruct ci k p.(puinst) (map (lift0 n) p.(pparams) ++ to_extended_list cd.(cstr_args)))
    (tConstruct ci k p'.(puinst) (map (lift0 n) p'.(pparams) ++ to_extended_list cd.(cstr_args)))
    (cstr_node_type ci md cd p.(puinst) (map (lift0 n) p.(pparams) ++ to_extended_list cd.(cstr_args)))).
  { eapply cumul_Construct; try eassumption.
    unfold cstr_telescope. rw /app_context rev_app_distr. exact cstrArgs. }
  pose proof (conv_read_at_ind wfΣ hNorm hInj cstrConv consL) as cstrConvL.
  pose proof (cumul_typing wfΣ _ _ _ _ _ cstrConvL).2 as consRL.
  destruct (type_conv_ind wfΣ hNorm hInj consRL consR) as [S0 indsConv].
  assert (indsConv' := ltac:(now apply cumul_Sym) : cumulSpec0 typing Σ (Γ ,,, Θ) Conv
    (tInd ci p.(puinst) (map (lift0 n) p.(pparams) ++ idxL)) (tInd ci p'.(puinst) (map (lift0 n) p'.(pparams) ++ idxR)) (tSort S0)).
  pose proof (cumul_typing wfΣ _ _ _ _ _ indsConv') as [indL' indR'].
  destruct (property1_ind_injective hInj _ _ _ _ _ _ _ _ _ indL' indR' indsConv')
    as (md1 & id1 & declared1 & _ & _ & _ & hargs).
  pose proof declared1 as d0. pose proof declaredInd as d1.
  unshelve eapply declared_inductive_to_gen in d0, d1; tea.
  destruct (declared_inductive_inj d0 d1) as [<- <-]. clear d0 d1.
  destruct (case_predicate_conv_subslet wfΣ wfΘ declaredInd sideL sideR consL consR instances
    (PCUICComputationalNormalSound.ComputationalSoundness.cumul_ctx_inst_typed_of_conv wfΣ hargs) cstrConvL)
    as (sind & sind' & hτ & hτ' & hsub).
  assert (lengths : #|predctx| = #|predctx'|).
  { pose proof (All2_fold_length predicates) as l. rw !app_context_length in l. lia. }
  pose proof (conv_ctx_weaken_lift wfΘ lengths predicates) as liftedConv.
  rw lengthΘ -predicateContext -predicateContext' in liftedConv.
  pose proof (conv_ctx_sym (typing_wf_local returnL') (typing_wf_local returnR') liftedConv) as liftedConvSym.
  pose proof (weakening_cumulSpec0 (wfΣ := wfΣ) (Γ' := predctx) wfΘ (wf_local_closed_context wfPctx) returns)
    as cret.
  rw lengthΘ -predicateContext in cret. cbn in cret.
  exact (case_result_type_conv_sorts hNorm hInj (Ξ := case_predicate_context ci md id pr)
    declaredInd returnL' sideL consL returnR' sideR consR hτ hτ' hsub returnR'
    (conv_ctx_cumul_ctx liftedConvSym) (conv_ctx_cumul_ctx liftedConv)
    ltac:(cbn [preturn pl pr]; rw -lengths; exact cret)).
Qed.

(** The agreement supplies the conversion of each branch's assigned types
    at a common sort. Each context, type, body, and remaining branch list is
    compared using only smaller forms. *)
Theorem branches_declarative_comparison_step
    {bound Γ Δ ci md id p p' ctors brs brs' n m k} :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  normal_ctx_bridge Σ Γ Δ ->
  branches_declarative_agreement Σ Γ ci.(ci_ind) md id p p' k ctors brs brs' ->
  deep_branches Σ Γ ci md id p k ctors brs n ->
  deep_branches Σ Δ ci md id p' k ctors brs' m ->
  nf_size n <= bound -> normal_form_eqb Σ n m = true.
Proof.
  intros typesComplete termsComplete bridge agreement.
  induction agreement in n, m |- *; intros left right smaller.
  - unfold deep_branches in left, right. depelim left. depelim right.
    apply normal_form_eqb_refl.
  - rename c into contexts. destruct s as [T bodies]. destruct s0 as [S typesConverted].
    unfold deep_branches in left, right. depelim left. depelim right.
    rw !case_branch_type_fst in left1, left2, left3, right1, right2, right3.
    destruct (context_conversion_comparison_step typesComplete termsComplete
      bridge contexts
      (typing_wf_local (deep_type_has_type Σ _ _ _ _ left2))
      (typing_wf_local (deep_type_has_type Σ _ _ _ _ right2))
      left1 right1 ltac:(cbn [nf_size] in smaller; lia))
      as [contextsEqual extended].
    assert (typesEqual : normal_form_eqb Σ nty nty0 = true).
    { eapply typesComplete;
        [cbn [nf_size] in smaller; lia|exact extended|exact left2|exact right2|exact typesConverted]. }
    assert (bodiesEqual : normal_form_eqb Σ nb nb0 = true).
    { eapply termsComplete;
        [cbn [nf_size] in smaller; lia|exact extended|exact left3|exact right3|exact bodies
        |exists S; exact typesConverted]. }
    pose proof (IHagreement _ _ left4 right4
      ltac:(cbn [nf_size] in smaller; lia)) as tailEqual.
    cbn [normal_form_eqb]. now rw contextsEqual typesEqual bodiesEqual tailEqual.
Qed.


Lemma branch_declarative_entry
    {Γ ci md id cd kk p p' br br' sp sp' T} :
  wf_local Σ Γ -> declared_constructor Σ (ci, kk) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) p.(puinst) ->
  consistent_instance_ext Σ md.(ind_universes) p'.(puinst) ->
  cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst) ->
  context_assumptions md.(ind_params) = #|p.(pparams)| ->
  context_assumptions md.(ind_params) = #|p'.(pparams)| ->
  context_subst md.(ind_params)@[p.(puinst)] p.(pparams) sp ->
  context_subst md.(ind_params)@[p'.(puinst)] p'.(pparams) sp' ->
  conv_subslet2 (Σ := Σ) Γ sp sp'
    md.(ind_params)@[p.(puinst)] md.(ind_params)@[p'.(puinst)] ->
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci md cd) ->
  eq_context_upto_names br'.(bcontext) (cstr_branch_context ci md cd) ->
  wf_local Σ (Γ ,,, inst_case_branch_context p br) ->
  wf_local Σ (Γ ,,, inst_case_branch_context p' br') ->
  cumulSpec0 typing Σ (Γ ,,, inst_case_branch_context p br)
    Conv br.(bbody) br'.(bbody) T ->
  let Θ := case_branch_context ci md p (forget_types br.(bcontext)) cd in
  let Θ' := case_branch_context ci md p' (forget_types br'.(bcontext)) cd in
  conv_ctx Σ (Γ ,,, Θ) (Γ ,,, Θ') ×
    (∑ U, cumulSpec0 typing Σ (Γ ,,, Θ) Conv br.(bbody) br'.(bbody) U).
Proof.
  intros wfΓ declared instance instance' instances len len' sub sub' substitutions
    names names' wfBranch wfBranch' converted.
  cbn zeta.
  rw (case_branch_context_eq names) (case_branch_context_eq names').
  split; [|exists T; exact converted].
  exact (alpha_branch_ctx_cc_names (wfΣ := wfΣ) wfΓ declared
    instance instance' instances len len' sub sub' substitutions
    names names' wfBranch wfBranch').
Qed.

(** The kernel's parameter and branch conversions supply the instantiated
    context conversions used by the branch comparison step, and the
    conversion of the assigned branch types at a common sort. *)
Theorem branches_declarative_agreement_of_typing
    (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ)
    {Γ ci md id p p' ps ps' brs brs' typs} :
  wf_local Σ Γ -> declared_inductive Σ ci.(ci_ind) md id ->
  consistent_instance_ext Σ md.(ind_universes) p.(puinst) ->
  consistent_instance_ext Σ md.(ind_universes) p'.(puinst) ->
  cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst) ->
  context_assumptions md.(ind_params) = #|p.(pparams)| ->
  context_assumptions md.(ind_params) = #|p'.(pparams)| ->
  cumul_ctx_inst (fun Ξ t u T => cumulSpec0 typing Σ Ξ Conv t u T) Γ
    (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
    (List.rev (ind_telescope md id p.(puinst))) ->
  case_side_conditions (fun Σ Ξ => wf_local Σ Ξ) typing Σ Γ ci p ps md id
    p.(pindices) (case_predicate_context ci.(ci_ind) md id p) ->
  case_side_conditions (fun Σ Ξ => wf_local Σ Ξ) typing Σ Γ ci p' ps' md id
    p'.(pindices) (case_predicate_context ci.(ci_ind) md id p') ->
  Σ ;;; Γ ,,, case_predicate_context ci.(ci_ind) md id p |- p.(preturn) : tSort ps ->
  Σ ;;; Γ ,,, case_predicate_context ci.(ci_ind) md id p' |- p'.(preturn) : tSort ps' ->
  conv_ctx Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
    (Γ ,,, case_predicate_context ci.(ci_ind) md id p') ->
  cumulSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
    Conv p.(preturn) p'.(preturn) (tSort ps) ->
  case_branch_typing (fun Σ Ξ => wf_local Σ Ξ) typing Σ Γ ci p ps md id
    (case_predicate_term ci md id p) brs ->
  case_branch_typing (fun Σ Ξ => wf_local Σ Ξ) typing Σ Γ ci p' ps' md id
    (case_predicate_term ci md id p') brs' ->
  cumul_branches (fun Ξ t u T => cumulSpec0 typing Σ Ξ Conv t u T)
    Γ p brs brs' typs ->
  branches_declarative_agreement Σ Γ ci.(ci_ind) md id p p' 0 id.(ind_ctors) brs brs'.
Proof.
  intros wfΓ declared instance instance' instances len len' parameters side side'
    returnL returnR predicateContexts returns typed typed' converted.
  assert (typedParameters : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
    (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
    (List.rev (ind_telescope md id p.(puinst)))).
  { eapply cumul_ctx_inst_impl; [exact parameters|].
    intros t u T comparison. exact (comparison, cumul_typing wfΣ _ _ _ _ _ comparison). }
  destruct (alpha_case_params_conv_subslet (wfΣ := wfΣ) wfΓ declared
    instance instance' instances len len' typedParameters)
    as (sp & sp' & sub & sub' & substitutions).
  destruct typed as [_ typed]. destruct typed' as [_ typed'].
  assert (info : All2i (fun k cd br =>
    declared_constructor Σ (ci.(ci_ind), k) md id cd ×
    eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd) ×
    wf_local Σ (Γ ,,, case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd))
    0 id.(ind_ctors) brs).
  { eapply All2i_impl; [exact (All2i_nth_hyp _ _ _ typed)|].
    intros i cd br [nth [names [wfBranch rest]]].
    split; [split; [exact declared|exact nth]|split; [exact names|]].
    rw case_branch_type_fst in wfBranch. exact wfBranch. }
  assert (info' : All2i (fun k cd br =>
    eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd) ×
    wf_local Σ (Γ ,,, case_branch_context ci.(ci_ind) md p' (forget_types br.(bcontext)) cd))
    0 id.(ind_ctors) brs').
  { eapply All2i_impl; [exact typed'|].
    intros i cd br [names [wfBranch rest]]. split; [exact names|].
    rw case_branch_type_fst in wfBranch. exact wfBranch. }
  clear typed typed' typedParameters.
  unfold cumul_branches in converted.
  induction info as [n|n cd br ctors brs [declaredCtor [names wfBranch]] info IH]
    in brs', typs, info', converted |- *.
  - depelim info'. constructor.
  - destruct brs' as [|br' brs']; depelim info'.
    destruct typs as [|T typs]; depelim converted.
    match goal with
    | H : _ × wf_local Σ (Γ ,,, case_branch_context _ _ p' _ _) |- _ =>
        destruct H as [names' wfBranch']
    end.
    match goal with
    | H : cumul_branch _ Γ p br br' T |- _ => destruct H as [binderNames bodies]
    end.
    assert (wfInst : wf_local Σ (Γ ,,, inst_case_branch_context p br)).
    { rw -(case_branch_context_eq names). exact wfBranch. }
    assert (wfInst' : wf_local Σ (Γ ,,, inst_case_branch_context p' br')).
    { rw -(case_branch_context_eq names'). exact wfBranch'. }
    destruct (branch_declarative_entry wfΓ declaredCtor instance instance' instances
      len len' sub sub' substitutions names names' wfInst wfInst' bodies)
      as [contexts bodyConversion].
    econstructor.
    + exact contexts.
    + exact bodyConversion.
    + exact (branch_type_conv_sorts hNorm hInj declaredCtor side side' returnL returnR
        instances parameters predicateContexts returns names names' wfBranch wfBranch'
        contexts).
    + eapply IH; eassumption.
Qed.


Lemma predicate_declarative_context_conversion
    {Γ ci md id p p' ps ps'} :
  wf_local Σ Γ -> declared_inductive Σ ci.(ci_ind) md id ->
  case_side_conditions (fun Σ Ξ => wf_local Σ Ξ) typing Σ Γ ci p ps md id
    p.(pindices) (case_predicate_context ci.(ci_ind) md id p) ->
  case_side_conditions (fun Σ Ξ => wf_local Σ Ξ) typing Σ Γ ci p' ps' md id
    p'.(pindices) (case_predicate_context ci.(ci_ind) md id p') ->
  cumul_predicate (fun Ξ t u T => cumulSpec0 typing Σ Ξ Conv t u T)
    (compare_universe Σ Conv) Γ p p'
    (List.rev (ind_telescope md id p.(puinst))) p.(psort) ->
  conv_ctx Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
    (Γ ,,, case_predicate_context ci.(ci_ind) md id p') ×
  cumulSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
    Conv p.(preturn) p'.(preturn) (tSort p.(psort)).
Proof.
  intros wfΓ declared side side' [parameters [instances [names returns]]].
  destruct side as [_ pred instance wfPred predNames _ _ _ _ _ _ _].
  destruct side' as [_ pred' instance' wfPred' predNames' _ _ _ _ _ _ _].
  assert (len : context_assumptions md.(ind_params) = #|p.(pparams)|).
  { rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 declared)).
    symmetry. exact (proj1 pred). }
  assert (len' : context_assumptions md.(ind_params) = #|p'.(pparams)|).
  { rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 declared)).
    symmetry. exact (proj1 pred'). }
  assert (typedParameters : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
    (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
    (List.rev (ind_telescope md id p.(puinst)))).
  { eapply cumul_ctx_inst_impl; [exact parameters|].
    intros t u T comparison. exact (comparison, cumul_typing wfΣ _ _ _ _ _ comparison). }
  destruct (alpha_case_params_conv_subslet (wfΣ := wfΣ) wfΓ declared
    instance instance' instances len len' typedParameters)
    as (sp & sp' & sub & sub' & substitutions).
  assert (parameterPairs : cumul_ctx_inst
    (fun Ξ a b A => cumulSpec0 typing Σ Ξ Conv a b A) Γ p.(pparams) p'.(pparams)
    (List.rev (ind_params md)@[p.(puinst)])).
  { pose proof parameters as walk.
    rw /ind_telescope /app_context subst_instance_app List.rev_app_distr in walk.
    eapply (PCUICComputationalNormalSound.ComputationalSoundness.cumul_ctx_inst_app_left
      _ _ _ _ _ _ _ _ walk).
    Unshelve.
    - rw context_assumptions_rev context_assumptions_subst_instance. lia.
    - lia. }
  pose proof (case_predicate_context_eq predNames) as contextLeft.
  pose proof (case_predicate_context_eq predNames') as contextRight.
  rw contextLeft in wfPred. rw contextRight in wfPred'.
  split.
  - rw contextLeft contextRight.
    exact (alpha_predicate_ctx_cc_names_tel (wfΣ := wfΣ) wfΓ declared
      instance instance' instances len len' sub sub' substitutions
      parameterPairs predNames predNames' wfPred wfPred').
  - rw contextLeft. exact returns.
Qed.

Theorem branches_cumul_comparison_step
    (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ)
    {bound Γ Δ ci md id p p' ps ps' brs brs' typs n m} :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  normal_ctx_bridge Σ Γ Δ -> wf_local Σ Γ ->
  declared_inductive Σ ci.(ci_ind) md id ->
  case_side_conditions (fun Σ Ξ => wf_local Σ Ξ) typing Σ Γ ci p ps md id
    p.(pindices) (case_predicate_context ci.(ci_ind) md id p) ->
  case_side_conditions (fun Σ Ξ => wf_local Σ Ξ) typing Σ Γ ci p' ps' md id
    p'.(pindices) (case_predicate_context ci.(ci_ind) md id p') ->
  Σ ;;; Γ ,,, case_predicate_context ci.(ci_ind) md id p |- p.(preturn) : tSort ps ->
  Σ ;;; Γ ,,, case_predicate_context ci.(ci_ind) md id p' |- p'.(preturn) : tSort ps' ->
  cumul_predicate (fun Ξ t u T => cumulSpec0 typing Σ Ξ Conv t u T)
    (compare_universe Σ Conv) Γ p p'
    (List.rev (ind_telescope md id p.(puinst))) p.(psort) ->
  case_branch_typing (fun Σ Ξ => wf_local Σ Ξ) typing Σ Γ ci p ps md id
    (case_predicate_term ci md id p) brs ->
  case_branch_typing (fun Σ Ξ => wf_local Σ Ξ) typing Σ Γ ci p' ps' md id
    (case_predicate_term ci md id p') brs' ->
  cumul_branches (fun Ξ t u T => cumulSpec0 typing Σ Ξ Conv t u T)
    Γ p brs brs' typs ->
  deep_branches Σ Γ ci md id p 0 id.(ind_ctors) brs n ->
  deep_branches Σ Δ ci md id p' 0 id.(ind_ctors) brs' m ->
  nf_size n <= bound -> normal_form_eqb Σ n m = true.
Proof.
  intros typesComplete termsComplete bridge wfΓ declared side side' returnL returnR
    predicates typed typed' converted.
  assert (ps = p.(psort)) as sortL by (destruct side; congruence).
  destruct (predicate_declarative_context_conversion wfΓ declared side side' predicates)
    as [predicateContexts returns].
  rw -sortL in returns.
  pose proof side as sideL. pose proof side' as sideR.
  destruct side as [_ pred instance _ _ _ _ _ _ _ _ _].
  destruct side' as [_ pred' instance' _ _ _ _ _ _ _ _ _].
  assert (len : context_assumptions md.(ind_params) = #|p.(pparams)|).
  { rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 declared)).
    symmetry. exact (proj1 pred). }
  assert (len' : context_assumptions md.(ind_params) = #|p'.(pparams)|).
  { rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 declared)).
    symmetry. exact (proj1 pred'). }
  pose proof (branches_declarative_agreement_of_typing hNorm hInj wfΓ declared
    instance instance' predicates.2.1 len len' predicates.1 sideL sideR returnL returnR
    predicateContexts returns typed typed' converted)
    as agreement.
  exact (branches_declarative_comparison_step typesComplete termsComplete
    bridge agreement).
Qed.


(** Declarative case agreement supplies conversion of the source cases,
    independently of the retained normalization guard tests. *)
Lemma declarative_neutral_case_conversion
    (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ) {Γ ci p c brs u A B} :
  declarative_neutral_agree Σ Γ (tCase ci p c brs) u ->
  typing Σ Γ (tCase ci p c brs) A -> typing Σ Γ u B ->
  cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) u A.
Proof.
  intros agreement typed typed'.
  destruct (declarative_neutral_case_left agreement)
    as (p' & c' & brs' & typs & indices & md & id & node & declared &
      predicateSorts & predicates & scrutinees & branchConversions).
  subst u.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts typed)
    as (ps & mdL & idL & declaredL & returnL & scrutineeL & sideL & branchesL).
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts typed')
    as (ps' & mdR & idR & declaredR & returnR & scrutineeR & sideR & branchesR).
  pose proof declared as dg. pose proof declaredL as dL. pose proof declaredR as dR.
  unshelve eapply declared_inductive_to_gen in dg, dL, dR; tea.
  destruct (declared_inductive_inj dg dL) as [<- <-].
  destruct (declared_inductive_inj dg dR) as [<- <-].
  assert (ps = p.(psort)) as -> by (destruct sideL; congruence).
  assert (ps' = p'.(psort)) as -> by (destruct sideR; congruence).
  pose proof (typing_wf_local typed) as wfΓ.
  destruct (predicate_declarative_context_conversion wfΓ declared sideL sideR predicates)
    as [contexts returns].
  assert (parameters : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
    (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
    (List.rev (ind_telescope mdR idR p.(puinst)))).
  { eapply cumul_ctx_inst_impl; [exact predicates.1|].
    intros t u T comparison. exact (comparison, cumul_typing wfΣ _ _ _ _ _ comparison). }
  assert (reverseSorts : compare_sort Σ Conv p'.(psort) p.(psort)).
  { apply normal_sort_eqb_spec. apply normal_sort_eqb_sym.
    now apply normal_sort_eqb_spec. }
  pose proof (typing_wf_local returnL) as wfPred.
  pose proof (typing_wf_local returnR) as wfPred'.
  pose proof (case_comparison_assembled wfΣ wfΓ declared returnL sideL branchesL scrutineeL
    returnR sideR branchesR scrutineeR predicateSorts
    reverseSorts predicates.2.1 parameters
    (conv_read_at_ind wfΣ hNorm hInj scrutinees scrutineeL) branchConversions returns
    normal_ctx_data_eq_refl wfPred'
    (conv_ctx_cumul_ctx (conv_ctx_sym wfPred wfPred' contexts))
    (conv_ctx_cumul_ctx contexts)) as cases.
  eapply (PCUICAlphaAdmissible.conv_retarget_head (wfΣ := wfΣ)); [econstructor; [exact declared|reflexivity]|exact typed|exact cases].
Qed.

(** The result types of two agreeing cases convert at a common sort: the
    return conversion is instantiated at the converted indices and
    scrutinees. *)
Lemma declarative_neutral_case_result_types
    (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ)
    {Γ ci p c brs p' c' brs' md id md' id' A B} :
  declarative_neutral_agree Σ Γ (tCase ci p c brs) (tCase ci p' c' brs') ->
  declared_inductive Σ ci.(ci_ind) md id ->
  declared_inductive Σ ci.(ci_ind) md' id' ->
  typing Σ Γ (tCase ci p c brs) A -> typing Σ Γ (tCase ci p' c' brs') B ->
  ∑ S, cumulSpec0 typing Σ Γ Conv
    (case_result_type ci md id p p.(pindices) c)
    (case_result_type ci md' id' p' p'.(pindices) c') (tSort S).
Proof.
  intros agreement declared0 declared0' typed typed'.
  destruct (declarative_neutral_case_left agreement)
    as (p'' & c'' & brs'' & typs & indices & md1 & id1 & node & declared &
      predicateSorts & predicates & scrutinees & branchConversions).
  noconf node.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts typed)
    as (ps & mdL & idL & declaredL & returnL & scrutineeL & sideL & branchesL).
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts typed')
    as (ps' & mdR & idR & declaredR & returnR & scrutineeR & sideR & branchesR).
  pose proof declared as dg. pose proof declaredL as dL. pose proof declaredR as dR.
  pose proof declared0 as d0. pose proof declared0' as d0'.
  unshelve eapply declared_inductive_to_gen in dg, dL, dR, d0, d0'; tea.
  destruct (declared_inductive_inj dg dL) as [<- <-].
  destruct (declared_inductive_inj dg dR) as [<- <-].
  destruct (declared_inductive_inj dg d0) as [<- <-].
  destruct (declared_inductive_inj dg d0') as [<- <-].
  pose proof (typing_wf_local typed) as wfΓ.
  destruct (predicate_declarative_context_conversion wfΓ declared sideL sideR predicates)
    as [contexts returns].
  assert (ps = p.(psort)) as -> by (destruct sideL; congruence).
  assert (parameters : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
    (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
    (List.rev (ind_telescope md' id' p.(puinst)))).
  { eapply cumul_ctx_inst_impl; [exact predicates.1|].
    intros t u T comparison. exact (comparison, cumul_typing wfΣ _ _ _ _ _ comparison). }
  pose proof (typing_wf_local returnL) as wfPred.
  pose proof (typing_wf_local returnR) as wfPred'.
  pose proof (conv_read_at_ind wfΣ hNorm hInj scrutinees scrutineeL) as scrutineesAt.
  destruct (case_predicate_conv_subslet wfΣ wfΓ declared sideL sideR scrutineeL scrutineeR
    predicates.2.1 parameters scrutineesAt) as (sind & sind' & hτ & hτ' & hsub).
  exact (case_result_type_conv_sorts hNorm hInj declared returnL sideL scrutineeL
    returnR sideR scrutineeR hτ hτ' hsub returnR
    (conv_ctx_cumul_ctx (conv_ctx_sym wfPred wfPred' contexts))
    (conv_ctx_cumul_ctx contexts) returns).
Qed.

(** A relevant, nonrecord inductive admits the neutral term form directly.
    The existing type certificates supply the typing and comparison data. *)
Lemma relevant_ind_type_sort {Γ i u args md id n s} :
  declared_inductive Σ i md id -> id.(ind_relevance) = Relevant ->
  deep_type_whnf Σ Γ (tInd i u args) n s -> Sort.is_sprop s = false.
Proof.
  intros declared relevant cert. unfold deep_type_whnf in cert. depelim cert.
  all: try solve [exfalso; now eapply deep_whne_not_ind].
  pose proof declared as dg. pose proof d as dg'.
  unshelve eapply declared_inductive_to_gen in dg, dg'; tea.
  destruct (declared_inductive_inj dg dg') as [<- <-].
  pose proof (ind_relevance_compat (on_declared_inductive declared).2) as rel.
  rw relevant in rel.
  destruct s, idecl.(ind_sort); cbn in *; try discriminate; reflexivity.
Qed.

Lemma relevant_ind_neutral_normal_certificate
    {Γ i u args md id t n nI s Tc nTc si} :
  declared_inductive Σ i md id -> id.(ind_relevance) = Relevant ->
  eta_record id = false -> typing Σ Γ t (tInd i u args) ->
  deep_type_whnf Σ Γ (tInd i u args) nI s ->
  deep_neutral Σ Γ t n Tc si -> deep_type Σ Γ Tc nTc si ->
  normal_form_eqb Σ nI nTc = true -> normal_sort_eqb Σ si s = true ->
  deep_normal Σ Γ t n (tInd i u args) nI s.
Proof.
  intros declared relevant nonrecord typed ind neutral inferred forms sorts.
  pose proof (normal_derivation_type_sorting Σ _ ind) as sorted.
  eapply dn_normal_red.
  - destruct (typing_head sorted) as (H & hH & hAH).
    eapply dn_red_type; [exact sorted|apply dn_red_refl|apply dn_whnf_ind|exact hH|].
    exact (cumul_Refl typing Σ Γ Conv _ _ hAH).
  - destruct (typing_head typed) as (H & hH & htH).
    eapply dn_red_term; [exact sorted|exact typed|apply dn_red_refl| |exact hH|].
    + apply dn_whnf_ne. exact (normal_derivation_neutral_whne wfΣ neutral).
    + exact (cumul_Refl typing Σ Γ Conv _ _ htH).
  - eapply dn_normal_neutral.
    + exact typed.
    + exact ind.
    + exact I.
    + intros i' u' args' md' id' node declared'. noconf node.
      pose proof declared as dg. pose proof declared' as dg'.
      unshelve eapply declared_inductive_to_gen in dg, dg'; tea.
      destruct (declared_inductive_inj dg dg') as [<- <-]. exact nonrecord.
    + exact neutral.
    + exact inferred.
    + apply normal_form_eqb_leqb. now rw normal_form_eqb_sym.
  - exact (relevant_ind_type_sort declared relevant ind).
Qed.

(** Relevant cases compare different predicate instances, parameters,
    returns, and branch bodies. All component forms are unrestricted. *)
Theorem neutral_case_relevant_declarative_comparison_step
    (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ) {bound Γ Δ ci p c brs u n m A B s s' md id} :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  normal_ctx_bridge Σ Γ Δ ->
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  declarative_neutral_agree Σ Γ (tCase ci p c brs) u ->
  deep_neutral Σ Γ (tCase ci p c brs) n A s ->
  deep_neutral Σ Δ u m B s' ->
  nf_size n <= bound -> normal_form_eqb Σ n m = true.
Proof.
  intros typesComplete termsComplete bridge declared relevant
    agreement left right smaller.
  destruct (declarative_neutral_case_left agreement)
    as (p' & c' & brs' & typs & indices & mdG & idG & node & declaredG &
      predicateSorts & predicates & scrutinees & branchConversions).
  subst u.
  destruct (normal_derivation_neutral_case_relevant wfΣ _ left _ _ declared relevant)
    as (np & nctx & nret & nbs & nc & shape).
  destruct (normal_derivation_neutral_case_relevant wfΣ _ right _ _ declared relevant)
    as (mp & mctx & mret & mbs & mc & shape').
  subst n m.
  destruct (normal_derivation_neutral_case_inv wfΣ declared relevant left)
    as (ciL & pL & cL & brsL & mdL & idL & siL & sIL & nIL & TcL & nTcL &
      nodeL & _ & _ & _ & _ & _ & declaredL & caseL & castL & scrutineeL & sideL & typedBranchesL &
      argsL & contextL & returnL & branchesL & neutralL & indL & typeL & formsL & sortsL).
  destruct (normal_derivation_neutral_case_inv wfΣ declared relevant right)
    as (ciR & pR & cR & brsR & mdR & idR & siR & sIR & nIR & TcR & nTcR &
      nodeR & _ & _ & _ & _ & _ & declaredR & caseR & castR & scrutineeR & sideR & typedBranchesR &
      argsR & contextR & returnR & branchesR & neutralR & indR & typeR & formsR & sortsR).
  noconf nodeL. noconf nodeR.
  pose proof declared as dg. pose proof declaredG as dG.
  pose proof declaredL as dL. pose proof declaredR as dR.
  unshelve eapply declared_inductive_to_gen in dg, dG, dL, dR; tea.
  destruct (declared_inductive_inj dg dG) as [<- <-].
  destruct (declared_inductive_inj dg dL) as [<- <-].
  destruct (declared_inductive_inj dg dR) as [<- <-].
  pose proof (typing_wf_local scrutineeL) as wfΓ.
  pose proof (case_side_conditions_bridge wfΣ bridge wfΓ sideR) as sideRHere.
  pose proof (case_branch_typing_bridge wfΣ bridge wfΓ typedBranchesR) as typedBranchesRHere.
  pose proof sideL as [_ _ instanceL _ _ _ _ _ _ _ _ _].
  pose proof sideRHere as [_ _ instanceR _ _ _ _ _ _ _ _ _].
  pose proof (args_declarative_comparison_step termsComplete bridge
    (ind_args_walk wfΓ declared instanceL instanceR
      predicates.2.1 predicates.1) argsL argsR
    ltac:(cbn [nf_size] in smaller; lia)) as argsEqual.
  destruct (predicate_declarative_context_conversion wfΓ declared sideL sideRHere predicates)
    as [contextsConverted returnsConverted].
  destruct (context_conversion_comparison_step typesComplete termsComplete
    bridge contextsConverted
    (typing_wf_local (deep_type_has_type Σ _ _ _ _ returnL))
    (typing_wf_local (deep_type_has_type Σ _ _ _ _ returnR))
    contextL contextR ltac:(cbn [nf_size] in smaller; lia))
    as [contextsEqual extended].
  assert (returnsEqual : normal_form_eqb Σ nret mret = true).
  { eapply typesComplete;
      [cbn [nf_size] in smaller; lia|exact extended|exact returnL|exact returnR|exact returnsConverted]. }
  pose proof (deep_type_has_type Σ _ _ _ _ returnL) as returnTypedL.
  assert (wfPredR : wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdR idR p'))
    by (destruct sideRHere; assumption).
  pose proof (context_conversion_typing
    (conv_ctx_sym (typing_wf_local returnTypedL) wfPredR contextsConverted) wfPredR
    (normal_ctx_bridge_typing wfΣ extended (deep_type_has_type Σ _ _ _ _ returnR)))
    as returnTypedR.
  pose proof (branches_cumul_comparison_step hNorm hInj typesComplete termsComplete
    bridge wfΓ declared sideL sideRHere returnTypedL returnTypedR predicates
    typedBranchesL typedBranchesRHere
    branchConversions branchesL branchesR
    ltac:(cbn [nf_size] in smaller; lia)) as branchesEqual.
  destruct sideL as [_ _ _ _ _ _ _ _ _ noEtaL _ _].
  destruct sideR as [_ _ _ _ _ _ _ _ _ noEtaR _ _].
  pose proof (relevant_ind_neutral_normal_certificate declared relevant noEtaL
    scrutineeL indL neutralL typeL formsL sortsL) as normalL.
  pose proof (relevant_ind_neutral_normal_certificate declared relevant noEtaR
    scrutineeR indR neutralR typeR formsR sortsR) as normalR.
  assert (scrutineesEqual : normal_form_eqb Σ nc mc = true).
  { eapply termsComplete;
      [cbn [nf_size] in smaller; lia|exact bridge|exact normalL|exact normalR|exact scrutinees|].
    eexists. eapply cumul_Ind; [exact wfΓ|exact declared|exact instanceL|exact instanceR
      |exact predicates.2.1|exact predicates.1]. }
  assert (sortsEqual : normal_sort_eqb Σ p.(psort) p'.(psort) = true).
  { now apply normal_sort_eqb_spec. }
  assert (instancesEqual : normal_form_eqb Σ
    (normal_instance p.(puinst)) (normal_instance p'.(puinst)) = true).
  { apply normal_instance_eqb_spec. exact predicates.2.1. }
  cbn [normal_form_eqb].
  now rw !eqb_refl sortsEqual instancesEqual argsEqual contextsEqual
    returnsEqual branchesEqual scrutineesEqual.
Qed.


(** Empty SProp elimination compares its retained predicate annotations and
    the proposition forms of its erased scrutinees across converted contexts. *)
Theorem neutral_case_empty_declarative_comparison_step
    (normalizes : DeepNormalizationIn Σ) (injective : Property1 Σ)
    {bound Γ Δ ci p c u n m A B s s' md id} :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  normal_ctx_bridge Σ Γ Δ ->
  declared_inductive Σ ci.(ci_ind) md id ->
  id.(ind_ctors) = [] -> id.(ind_relevance) = Irrelevant ->
  declarative_neutral_agree Σ Γ (tCase ci p c []) u ->
  deep_neutral Σ Γ (tCase ci p c []) n A s ->
  deep_neutral Σ Δ u m B s' ->
  nf_size n <= bound -> normal_form_eqb Σ n m = true.
Proof.
  intros typesComplete termsComplete bridge declared empty irrelevant
    agreement left right smaller.
  destruct (declarative_neutral_case_left agreement)
    as (p' & c' & brs' & typs & indices & mdG & idG & node & declaredG &
      predicateSorts & predicates & scrutinees & branchConversions).
  unfold cumul_branches in branchConversions. depelim branchConversions.
  subst u.
  destruct (normal_derivation_neutral_case_empty wfΣ _ left _ _ declared empty irrelevant)
    as (np & nctx & nret & nc & shape).
  destruct (normal_derivation_neutral_case_empty wfΣ _ right _ _ declared empty irrelevant)
    as (mp & mctx & mret & mc & shape').
  subst n m.
  destruct (normal_derivation_neutral_case_empty_inv wfΣ declared irrelevant left)
    as (ciL & pL & cL & mdL & idL & nIL &
      nodeL & _ & _ & _ & _ & _ & declaredL & _ & caseL & castL & scrutineeL & sideL & typedBranchesL &
      argsL & contextL & returnL & normalL).
  destruct (normal_derivation_neutral_case_empty_inv wfΣ declared irrelevant right)
    as (ciR & pR & cR & mdR & idR & nIR &
      nodeR & _ & _ & _ & _ & _ & declaredR & _ & caseR & castR & scrutineeR & sideR & typedBranchesR &
      argsR & contextR & returnR & normalR).
  noconf nodeL. noconf nodeR.
  pose proof declared as dg. pose proof declaredG as dG.
  pose proof declaredL as dL. pose proof declaredR as dR.
  unshelve eapply declared_inductive_to_gen in dg, dG, dL, dR; tea.
  destruct (declared_inductive_inj dg dG) as [<- <-].
  destruct (declared_inductive_inj dg dL) as [<- <-].
  destruct (declared_inductive_inj dg dR) as [<- <-].
  pose proof (typing_wf_local scrutineeL) as wfΓ.
  pose proof (case_side_conditions_bridge wfΣ bridge wfΓ sideR) as sideRHere.
  pose proof sideL as [_ _ instanceL _ _ _ _ _ _ _ _ _].
  pose proof sideRHere as [_ _ instanceR _ _ _ _ _ _ _ _ _].
  pose proof (args_declarative_comparison_step termsComplete bridge
    (ind_args_walk wfΓ declared instanceL instanceR
      predicates.2.1 predicates.1) argsL argsR
    ltac:(cbn [nf_size] in smaller; lia)) as argsEqual.
  destruct (predicate_declarative_context_conversion wfΓ declared sideL sideRHere predicates)
    as [contextsConverted returnsConverted].
  destruct (context_conversion_comparison_step typesComplete termsComplete
    bridge contextsConverted
    (typing_wf_local (deep_type_has_type Σ _ _ _ _ returnL))
    (typing_wf_local (deep_type_has_type Σ _ _ _ _ returnR))
    contextL contextR ltac:(cbn [nf_size] in smaller; lia))
    as [contextsEqual extended].
  assert (returnsEqual : normal_form_eqb Σ nret mret = true).
  { eapply typesComplete;
      [cbn [nf_size] in smaller; lia|exact extended|exact returnL|exact returnR|exact returnsConverted]. }
  pose proof (proof_declarative_comparison_step normalizes injective (s := sSProp) typesComplete
    bridge eq_refl normalL normalR scrutinees
    ltac:(cbn [nf_size] in smaller; lia)) as scrutineesEqual.
  assert (sortsEqual : normal_sort_eqb Σ p.(psort) p'.(psort) = true).
  { now apply normal_sort_eqb_spec. }
  assert (instancesEqual : normal_form_eqb Σ
    (normal_instance p.(puinst)) (normal_instance p'.(puinst)) = true).
  { apply normal_instance_eqb_spec. exact predicates.2.1. }
  cbn [normal_form_eqb].
  now rw !eqb_refl sortsEqual instancesEqual argsEqual contextsEqual
    returnsEqual scrutineesEqual.
Qed.

(** A context bridge preserves the number of declarations. *)
Lemma comparison_context_bridge_length {Γ Δ} :
  normal_ctx_bridge Σ Γ Δ -> #|Γ| = #|Δ|.
Proof.
  intros [Ξ [[converted wfΓ] [data wfΞ]]].
  pose proof (All2_fold_length (cumul_ctx_pb_undec converted)) as left.
  pose proof (All2_length data) as right. congruence.
Qed.

(** The singleton case's own typing supplies its branch body typing. *)
Lemma irrelevant_case_branch_body_typing {Γ ci p c brs}
    (d : irrelevant_case_data Σ Γ ci p c brs) :
  typing Σ (ic_context d) d.(ic_branch).(bbody) (ic_right d).
Proof.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts
    (ic_case_typing d))
    as (ps & md & id & declared & returnType & scrutinee & side & branches).
  pose proof declared as dg. pose proof (ic_declared d) as dg'.
  unshelve eapply declared_inductive_to_gen in dg, dg'; tea.
  destruct (declared_inductive_inj dg dg') as [declarations inductives].
  rw -declarations -inductives in branches.
  destruct branches as [_ branches].
  assert (constructorIndex : nth_error d.(ic_idecl).(ind_ctors) 0 = Some d.(ic_cdecl)).
  { rw (ic_one_constructor d). reflexivity. }
  assert (branchIndex : nth_error brs 0 = Some d.(ic_branch)).
  { exact (f_equal (fun bs => nth_error bs 0) (ic_one_branch d)). }
  destruct (All2i_nth_error_r _ _ _ _ _ _ branches branchIndex)
    as [cd [index [names [wfBranch [body sorted]]]]].
  rw constructorIndex in index. injection index as <-.
  exact body.
Qed.

(** A neutral case over an empty irrelevant inductive has no branches. *)
Definition neutral_case_no_branches_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral _ (tCase ci p c brs) _ _ _ =>
      forall md id, declared_inductive Σ ci.(ci_ind) md id ->
        id.(ind_ctors) = [] -> id.(ind_relevance) = Irrelevant -> brs = []
  | _ => unit
  end.

Lemma normal_derivation_neutral_case_no_branches j (h : certified_derivation Σ j) :
  neutral_case_no_branches_property j.
Proof.
  induction h; cbn [neutral_case_no_branches_property] in *; try exact tt;
    try (destruct (mkApps (tFix mfix idx) args) eqn:em;
      cbn; try exact tt; exfalso;
      apply (f_equal head) in em; rw head_mkApps in em;
      cbn in em; discriminate em).
  all: try (intros md' id' hd hctors hr).
  all: try reflexivity; try exact IHh1.
  - exfalso. pose proof d as dg. pose proof hd as dg'.
    unshelve eapply declared_inductive_to_gen in dg, dg'; tea.
    destruct (declared_inductive_inj dg dg') as [<- <-]. congruence.
  - exfalso. pose proof (ic_declared d) as dg. pose proof hd as dg'.
    unshelve eapply declared_inductive_to_gen in dg, dg'; tea.
    destruct (declared_inductive_inj dg dg') as [_ eqId].
    pose proof (ic_one_constructor d) as one. rw -eqId hctors in one. discriminate.
Qed.

(** Both tests of a stuck singleton SProp case compare using only smaller
    type forms. Case conversion gives the lifted result-type conversion;
    branch-body conversion gives the branch result-type conversion. *)
Theorem irrelevant_case_guard_declarative_comparison_step
    (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ) {bound Γ Δ ci p p' c c' brs brs' nl nr ml mr}
    (d : irrelevant_case_data Σ Γ ci p c brs)
    (d' : irrelevant_case_data Σ Δ ci p' c' brs') :
  type_comparison_below Σ bound -> normal_ctx_bridge Σ Γ Δ ->
  normal_ctx_bridge Σ (ic_context d) (ic_context d') ->
  declarative_neutral_agree Σ Γ (tCase ci p c brs) (tCase ci p' c' brs') ->
  (∑ S, cumulSpec0 typing Σ (ic_context d) Conv
    (ic_right d) (ic_right d') (tSort S)) ->
  deep_type Σ (ic_context d) (ic_left d) nl d.(ic_sort) ->
  deep_type Σ (ic_context d) (ic_right d) nr d.(ic_sort) ->
  deep_type Σ (ic_context d') (ic_left d') ml d'.(ic_sort) ->
  deep_type Σ (ic_context d') (ic_right d') mr d'.(ic_sort) ->
  nf_size nl < bound -> nf_size nr < bound ->
  normal_form_eqb Σ nl ml = true × normal_form_eqb Σ nr mr = true.
Proof.
  intros typesComplete bridge branchBridge agreement [S branchResults]
    leftTest rightTest leftTest' rightTest' smallerLeft smallerRight.
  pose proof (ic_case_typing d) as typed.
  pose proof (normal_ctx_bridge_typing wfΣ bridge (ic_case_typing d')) as typed'.
  destruct (declarative_neutral_case_result_types hNorm hInj agreement
    (ic_declared d) (ic_declared d') typed typed') as [R results].
  pose proof (weakening_cumulSpec0_0 (wfΣ := wfΣ) (ic_context_wf d)
    (typing_closed_context typed) results) as liftedResults.
  assert (depths :
    #|(case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p d.(ic_branch) d.(ic_cdecl)).1| =
    #|(case_branch_result ci d'.(ic_mdecl) d'.(ic_idecl) p' d'.(ic_branch) d'.(ic_cdecl)).1|).
  { pose proof (comparison_context_bridge_length bridge) as ambient.
    pose proof (comparison_context_bridge_length branchBridge) as extended.
    unfold ic_context, app_context in extended. rw !length_app in extended. lia. }
  assert (lefts : normal_form_eqb Σ nl ml = true).
  { eapply typesComplete;
      [exact smallerLeft|exact branchBridge|exact leftTest|exact leftTest'|].
    unfold ic_left, case_comparison_left. rw -depths.
    exact liftedResults. }
  split; [exact lefts|].
  eapply typesComplete;
    [exact smallerRight|exact branchBridge|exact rightTest|exact rightTest'|exact branchResults].
Qed.

(** An irrelevant case with a nonempty constructor list retains two tests. *)
Definition neutral_case_nonempty_irrel_form_property
    (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral _ (tCase ci p c brs) n _ _ =>
      forall md id, declared_inductive Σ ci.(ci_ind) md id ->
        id.(ind_relevance) = Irrelevant -> id.(ind_ctors) <> [] ->
        ∑ np nctx nret nbs nc nl nr,
          n = nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
            (normal_instance p.(puinst)) np nctx nret nbs nc
            (nfCons nl (nfCons nr nfNil))
  | _ => unit
  end.

Lemma normal_derivation_neutral_case_nonempty_irrel_form {j}
    (h : certified_derivation Σ j) : neutral_case_nonempty_irrel_form_property j.
Proof.
  induction h; cbn [neutral_case_nonempty_irrel_form_property] in *; try exact tt;
    try (destruct (mkApps (tFix mfix idx) args) eqn:em;
      cbn; try exact tt; exfalso;
      apply (f_equal head) in em; rw head_mkApps in em;
      cbn in em; discriminate em).
  - intros md id declared irrelevant nonempty. exfalso.
    pose proof d as dg. pose proof declared as dg'.
    unshelve eapply declared_inductive_to_gen in dg, dg'; tea.
    destruct (declared_inductive_inj dg dg') as [<- <-]. congruence.
  - intros md id declared irrelevant nonempty.
    exists nparams, nctx, nret, nbs, nc, nl, nr. reflexivity.
  - intros md id declared irrelevant nonempty. exfalso.
    pose proof d as dg. pose proof declared as dg'.
    unshelve eapply declared_inductive_to_gen in dg, dg'; tea.
    destruct (declared_inductive_inj dg dg') as [<- <-]. congruence.
  - exact IHh1.
Qed.

Lemma singleton_branch_declarative_context_bridge
    {bound Γ Δ ci md id p p' cd br br' n m} :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  normal_ctx_bridge Σ Γ Δ ->
  conv_ctx Σ (Γ ,,, (case_branch_result ci md id p br cd).1)
    (Γ ,,, (case_branch_result ci md id p' br' cd).1) ->
  deep_branches Σ Γ ci md id p 0 [cd] [br] n ->
  deep_branches Σ Δ ci md id p' 0 [cd] [br'] m ->
  nf_size n <= bound ->
  normal_ctx_bridge Σ (Γ ,,, (case_branch_result ci md id p br cd).1)
    (Δ ,,, (case_branch_result ci md id p' br' cd).1).
Proof.
  intros typesComplete termsComplete bridge contexts left right smaller.
  unfold deep_branches in left, right. depelim left. depelim right.
  destruct (context_conversion_comparison_step typesComplete termsComplete
    bridge contexts
    (typing_wf_local (deep_type_has_type Σ _ _ _ _ left2))
    (typing_wf_local (deep_type_has_type Σ _ _ _ _ right2))
    left1 right1 ltac:(cbn [nf_size] in smaller; lia)) as [_ extended].
  exact extended.
Qed.

(** Nonempty SProp cases compare all retained annotations, their erased
    scrutinees, and both guard type forms across convertible contexts. *)
Theorem neutral_case_irrel_declarative_comparison_step
    (normalizes : DeepNormalizationIn Σ) (injective : Property1 Σ)
    {bound Γ Δ ci p c brs u n m A B s s' md id} :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  normal_ctx_bridge Σ Γ Δ ->
  declared_inductive Σ ci.(ci_ind) md id ->
  id.(ind_relevance) = Irrelevant -> id.(ind_ctors) <> [] ->
  declarative_neutral_agree Σ Γ (tCase ci p c brs) u ->
  deep_neutral Σ Γ (tCase ci p c brs) n A s ->
  deep_neutral Σ Δ u m B s' ->
  nf_size n <= bound -> normal_form_eqb Σ n m = true.
Proof.
  intros typesComplete termsComplete bridge declared irrelevant nonempty
    agreement left right smaller.
  destruct (declarative_neutral_case_left agreement)
    as (p' & c' & brs' & typs & indices & mdG & idG & node & declaredG &
      predicateSorts & predicates & scrutinees & branchConversions).
  subst u.
  destruct (normal_derivation_neutral_case_nonempty_irrel_form left
    md id declared irrelevant nonempty)
    as (np & nctx & nret & nbs & nc & nl & nr & shape).
  destruct (normal_derivation_neutral_case_nonempty_irrel_form right
    md id declared irrelevant nonempty)
    as (mp & mctx & mret & mbs & mc & ml & mr & shape').
  subst n m.
  destruct (normal_derivation_neutral_case_irrel_inv wfΣ left)
    as (ciL & pL & cL & brsL & dL & nIL &
      nodeL & _ & _ & _ & _ & _ & _ & testLL & testRL & sideL & typedBranchesL &
      argsL & contextL & returnL & branchesL & normalL).
  destruct (normal_derivation_neutral_case_irrel_inv wfΣ right)
    as (ciR & pR & cR & brsR & dR & nIR &
      nodeR & _ & _ & _ & _ & _ & _ & testLR & testRR & sideR & typedBranchesR &
      argsR & contextR & returnR & branchesR & normalR).
  noconf nodeL. noconf nodeR.
  pose proof declared as dg. pose proof declaredG as dG.
  pose proof (ic_declared dL) as dLdecl. pose proof (ic_declared dR) as dRdecl.
  unshelve eapply declared_inductive_to_gen in dg, dG, dLdecl, dRdecl; tea.
  destruct (declared_inductive_inj dg dG) as [mdEqG idEqG].
  destruct (declared_inductive_inj dg dLdecl) as [mdEqL idEqL].
  destruct (declared_inductive_inj dg dRdecl) as [mdEqR idEqR].
  rw mdEqG idEqG in predicates.
  rw mdEqL idEqL in sideL typedBranchesL argsL contextL returnL branchesL.
  rw mdEqR idEqR in sideR typedBranchesR argsR contextR returnR branchesR.
  pose proof (ic_one_constructor dL) as ctorsL.
  pose proof (ic_one_constructor dR) as ctorsR.
  rw idEqL in ctorsL. rw idEqR in ctorsR.
  assert (sameCtor : dR.(ic_cdecl) = dL.(ic_cdecl)) by congruence.
  pose proof branchesL as singletonL. pose proof branchesR as singletonR.
  rw sameCtor in singletonR.
  rw -ctorsL -(ic_one_branch dL) in branchesL.
  rw -ctorsR -(ic_one_branch dR) in branchesR.
  pose proof (typing_wf_local (ic_scrutinee dL)) as wfΓ.
  pose proof (case_side_conditions_bridge wfΣ bridge wfΓ sideR) as sideRHere.
  pose proof (case_branch_typing_bridge wfΣ bridge wfΓ typedBranchesR) as typedBranchesRHere.
  pose proof sideL as [_ _ instanceL _ _ _ _ _ _ _ _ _].
  pose proof sideRHere as [_ _ instanceR _ _ _ _ _ _ _ _ _].
  pose proof (args_declarative_comparison_step termsComplete bridge
    (ind_args_walk wfΓ declared instanceL instanceR
      predicates.2.1 predicates.1) argsL argsR
    ltac:(cbn [nf_size] in smaller; lia)) as argsEqual.
  destruct (predicate_declarative_context_conversion wfΓ declared sideL sideRHere predicates)
    as [contextsConverted returnsConverted].
  destruct (context_conversion_comparison_step typesComplete termsComplete
    bridge contextsConverted
    (typing_wf_local (deep_type_has_type Σ _ _ _ _ returnL))
    (typing_wf_local (deep_type_has_type Σ _ _ _ _ returnR))
    contextL contextR ltac:(cbn [nf_size] in smaller; lia))
    as [contextsEqual extended].
  assert (returnsEqual : normal_form_eqb Σ nret mret = true).
  { eapply typesComplete;
      [cbn [nf_size] in smaller; lia|exact extended|exact returnL|exact returnR|exact returnsConverted]. }
  pose proof (deep_type_has_type Σ _ _ _ _ returnL) as returnTypedL.
  assert (wfPredR : wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p'))
    by (destruct sideRHere; assumption).
  pose proof (context_conversion_typing
    (conv_ctx_sym (typing_wf_local returnTypedL) wfPredR contextsConverted) wfPredR
    (normal_ctx_bridge_typing wfΣ extended (deep_type_has_type Σ _ _ _ _ returnR)))
    as returnTypedR.
  pose proof (branches_cumul_comparison_step normalizes injective typesComplete termsComplete
    bridge wfΓ declared sideL sideRHere returnTypedL returnTypedR predicates
    typedBranchesL typedBranchesRHere
    branchConversions branchesL branchesR
    ltac:(cbn [nf_size] in smaller; lia)) as branchesEqual.
  pose proof (proof_declarative_comparison_step normalizes injective (s := sSProp) typesComplete
    bridge eq_refl normalL normalR scrutinees
    ltac:(cbn [nf_size] in smaller; lia)) as scrutineesEqual.
  pose proof sideL as sideMetaL. pose proof sideRHere as sideMetaR.
  destruct sideMetaL as [_ predL _ _ _ _ _ _ _ _ _ _].
  destruct sideMetaR as [_ predR _ _ _ _ _ _ _ _ _ _].
  assert (lenL : context_assumptions md.(ind_params) = #|p.(pparams)|).
  { rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 declared)).
    symmetry. exact (proj1 predL). }
  assert (lenR : context_assumptions md.(ind_params) = #|p'.(pparams)|).
  { rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 declared)).
    symmetry. exact (proj1 predR). }
  pose proof (branches_declarative_agreement_of_typing normalizes injective wfΓ declared
    instanceL instanceR predicates.2.1 lenL lenR predicates.1 sideL sideRHere
    returnTypedL returnTypedR contextsConverted
    ltac:(replace s with p.(psort) by (destruct sideL; congruence); exact returnsConverted)
    typedBranchesL typedBranchesRHere branchConversions) as branchAgreement.
  assert (oneBranch :
    conv_ctx Σ (Γ ,,, (case_branch_result ci md id p dL.(ic_branch) dL.(ic_cdecl)).1)
      (Γ ,,, (case_branch_result ci md id p' dR.(ic_branch) dL.(ic_cdecl)).1) ×
    (∑ S, cumulSpec0 typing Σ
      (Γ ,,, (case_branch_result ci md id p dL.(ic_branch) dL.(ic_cdecl)).1)
      Conv (case_branch_result ci md id p dL.(ic_branch) dL.(ic_cdecl)).2
      (case_branch_result ci md id p' dR.(ic_branch) dL.(ic_cdecl)).2 (tSort S))).
  { set cd := dL.(ic_cdecl) in ctorsL |- *.
    set br := dL.(ic_branch).
    set br' := dR.(ic_branch).
    assert (branchesLeft : brs = [br]) by exact (ic_one_branch dL).
    assert (branchesRight : brs' = [br']) by exact (ic_one_branch dR).
    rw ctorsL branchesLeft branchesRight in branchAgreement.
    depelim branchAgreement.
    unfold case_branch_result. split; [rw !case_branch_type_fst; assumption|rw case_branch_type_fst; exact s1]. }
  destruct oneBranch as [branchContexts branchTypes].
  pose proof (singleton_branch_declarative_context_bridge typesComplete termsComplete
    bridge branchContexts singletonL singletonR
    ltac:(cbn [nf_size] in smaller; lia)) as branchBridge.
  assert (guardBridge : normal_ctx_bridge Σ (ic_context dL) (ic_context dR)).
  { unfold ic_context. rw mdEqL idEqL mdEqR idEqR sameCtor. exact branchBridge. }
  assert (guardTypes : ∑ S, cumulSpec0 typing Σ (ic_context dL)
    Conv (ic_right dL) (ic_right dR) (tSort S)).
  { unfold ic_context, ic_right. rw mdEqL idEqL mdEqR idEqR sameCtor. exact branchTypes. }
  destruct (irrelevant_case_guard_declarative_comparison_step normalizes injective dL dR typesComplete
    bridge guardBridge agreement guardTypes testLL testRL testLR testRR
    ltac:(cbn [nf_size] in smaller; lia) ltac:(cbn [nf_size] in smaller; lia))
    as [leftTestsEqual rightTestsEqual].
  assert (sortsEqual : normal_sort_eqb Σ p.(psort) p'.(psort) = true).
  { now apply normal_sort_eqb_spec. }
  assert (instancesEqual : normal_form_eqb Σ
    (normal_instance p.(puinst)) (normal_instance p'.(puinst)) = true).
  { apply normal_instance_eqb_spec. exact predicates.2.1. }
  cbn [normal_form_eqb].
  now rw !eqb_refl sortsEqual instancesEqual argsEqual contextsEqual
    returnsEqual branchesEqual scrutineesEqual leftTestsEqual rightTestsEqual.
Qed.

(** All case forms share the same smaller-child comparison interface. *)
Theorem neutral_case_declarative_comparison_step
    (normalizes : DeepNormalizationIn Σ) (injective : Property1 Σ)
    {bound Γ Δ ci p c brs u n m A B s s' md id} :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  normal_ctx_bridge Σ Γ Δ ->
  declared_inductive Σ ci.(ci_ind) md id ->
  declarative_neutral_agree Σ Γ (tCase ci p c brs) u ->
  deep_neutral Σ Γ (tCase ci p c brs) n A s ->
  deep_neutral Σ Δ u m B s' ->
  nf_size n <= bound -> normal_form_eqb Σ n m = true.
Proof.
  intros typesComplete termsComplete bridge declared agreement left right smaller.
  destruct id.(ind_relevance) eqn:relevance.
  - eapply neutral_case_relevant_declarative_comparison_step; eassumption.
  - destruct id.(ind_ctors) eqn:constructors.
    + assert (empty : brs = []).
      { exact (normal_derivation_neutral_case_no_branches _ left _ _ declared
          constructors relevance). }
      subst brs.
      eapply (neutral_case_empty_declarative_comparison_step normalizes injective); eassumption.
    + eapply (neutral_case_irrel_declarative_comparison_step normalizes injective);
        try eassumption.
      rw constructors. discriminate.
Qed.

End RecursiveComparison.
