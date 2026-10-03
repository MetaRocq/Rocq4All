(* Distributed under the terms of the MIT license. *)
(** Completeness of comparison for the typing-certified deep normal forms.

    [deep_normal_comparison_complete] proves the full statement under [wf Σ],
    [DeepNormalizationIn], [Property1] and [Property2]. It takes no context
    movement, retyping, substitution, case, or congruence completeness premise.

    The proof uses the strength of [Property2]: two normalizations can be
    placed in neutral applications of a fresh function. The neutral forms
    contain their argument forms, so neutral injectivity compares those forms.
    Weakening supplies the two argument derivations, and injectivity of normal
    form renaming reflects the result back into the original context. The
    observer permits different convertible domains and their compared sorts,
    which also proves retyping without assuming comparison completeness.

    The earlier derivation-by-derivation development is retained below.
    [comparison_complete_three] supplies its five transport/case properties
    using the proved theorems and keeps only the constant/fix/cofix callbacks.
    The full theorem is independent of those callbacks and of that assembly.

    This is the certified relation imported from [PCUICNormalCertificate].
    Computational normalization remains independently defined in
    [PCUICDeepNormal]; its constructors gain no typing premise here. *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICGlobalEnv PCUICConversionChain
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICWfUniverses
  PCUICClosedTyp PCUICIrrelevantFields PCUICOnFreeVars PCUICLiftSubst
  PCUICSigmaCalculus PCUICAlphaAdmissible PCUICCtxInst PCUICEquality
  PCUICContextSubst PCUICConversionBoundary PCUICAnnotatedSmash.
From MetaRocq.PCUIC Require PCUICAnnotatedProjection.
(** Required without importing, for [on_declared_inductive] alone. *)
From MetaRocq.PCUIC.Typing Require PCUICWeakeningEnvTyp.
(** And for [annotated_typing_boundary], the sorting of a term's type. *)
From MetaRocq.PCUIC Require PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalForms PCUICNormalFormEquality PCUICNormalInjectivity
  PCUICNormalSound.
From Stdlib Require Import ssreflect ssrbool.

(** These existing proofs concern the typing-certified relation.
    Computational normalization is defined independently in [PCUICDeepNormal]. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalRenaming PCUICNormalCertificateRename.
(** Required without importing: the file is about the computational
    normalization and its names would shadow the certified ones.  Only
    [cofix_case_scrutinee_absurd], which rejects a case node whose scrutinee
    is a cofixpoint application, is wanted here. *)
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalSound.
Import TypingCertificates.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** * Values do not step

    Every case of the determinism analysis below needs to know that a
    contraction rule and a congruence rule cannot both apply, and each time
    the reason is the same: the congruence asks a subterm to step, and the
    subterm the contraction matched on is a value.  This says it once. *)
Definition value_former (t : term) : bool :=
  match t with
  | tLambda _ _ _ _ _ _ | tConstruct _ _ _ _ | tSort _
  | tProd _ _ _ _ _ | tInd _ _ _ | tCoFix _ _ => true
  | _ => false
  end.

(** A constructor application is a value: in this syntax a constructor is
    fully applied, so [isConstruct_app] tests the node itself. *)
Lemma isConstruct_app_value_former t :
  isConstruct_app t = true -> value_former t = true.
Proof. destruct t; try discriminate; reflexivity. Qed.

Lemma value_former_head t : value_former t = true -> head t = t.
Proof. destruct t; try discriminate; reflexivity. Qed.

(** A fixed point applied to a spine is never one, whatever the spine: its
    head is the block, and a value former is its own head. *)
Lemma value_former_mkApps_fix mfix idx args :
  value_former (mkApps (tFix mfix idx) args) = false.
Proof.
  destruct (value_former (mkApps (tFix mfix idx) args)) eqn:e;
    [exfalso|reflexivity].
  pose proof (value_former_head _ e) as eh.
  rw head_mkApps in eh. cbn in eh.
  rw -eh in e. discriminate e.
Qed.

(** A node whose head is a fixpoint or a cofixpoint block is not one of the
    nodes the other rules match on, and with a nonempty spine that cannot be
    read off the node's own constructor, so the two HEADS are compared. *)
Ltac head_absurd :=
  match goal with
  | H : _ = mkApps (tFix _ _) _ |- _ => apply (f_equal head) in H
  | H : mkApps (tFix _ _) _ = _ |- _ => apply (f_equal head) in H
  | H : _ = mkApps (tCoFix _ _) _ |- _ => apply (f_equal head) in H
  | H : mkApps (tCoFix _ _) _ = _ |- _ => apply (f_equal head) in H
  end;
  match goal with
  | H : head _ = head _ |- _ => rw ?head_mkApps in H; cbn in H; discriminate H
  end.

Section StepValues.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma step_not_value_former Γ t u :
  whred1 Σ Γ t u -> value_former t = false.
Proof.
  intro h. depelim h; try reflexivity; apply value_former_mkApps_fix.
Qed.

(** The same for a cofixpoint applied to a spine, which the two case and
    projection unfoldings match their scrutinee against.  It cannot be read
    off the term's own constructor, since with a nonempty spine the term IS
    an application, so it is read off the HEAD, and the application rule is
    the one case that needs the induction hypothesis. *)
Definition head_cofix (t : term) : bool :=
  match head t with tCoFix _ _ => true | _ => false end.

Definition step_head_property (j : normalization_judgment) : Type :=
  match j with
  | nj_step _ t _ => head_cofix t = false
  | _ => unit
  end.

Lemma normal_derivation_step_head_not_cofix j (h : certified_derivation Σ j) :
  step_head_property j.
Proof.
  induction h; cbn [step_head_property] in *; try exact tt.
  all: unfold head_cofix in *.
  all: rw ?head_tapp ?head_mkApps; try reflexivity.
  (* the application congruence is the one case that recurses *)
  rw (head_tapp (mk_app_annot na sA sB A B a) f). exact IHh.
Qed.

Lemma step_not_mkApps_cofix Γ mfix idx args u :
  whred1 Σ Γ (mkApps (tCoFix mfix idx) args) u -> False.
Proof.
  intro h.
  pose proof (normal_derivation_step_head_not_cofix _ h) as hh.
  cbn [step_head_property] in hh. unfold head_cofix in hh.
  rw head_mkApps in hh. cbn in hh. discriminate hh.
Qed.

(** A weak-head neutral satisfies the same two facts as a term that steps,
    and they are needed for the same reason: to tell a contraction apart
    from the rule that left the term stuck. *)
Definition whne_value_property (j : normalization_judgment) : Type :=
  match j with
  | nj_whne _ t => (value_former t = false) * (head_cofix t = false)
  | _ => unit
  end.

Lemma normal_derivation_whne_value j (h : certified_derivation Σ j) :
  whne_value_property j.
Proof.
  induction h; cbn [whne_value_property] in *; try exact tt.
  all: unfold head_cofix in *.
  all: split; [try reflexivity|].
  all: rw ?head_tapp ?head_mkApps; try reflexivity.
  all: try apply value_former_mkApps_fix.
  (* the application is the one case that recurses *)
  rw (head_tapp (mk_app_annot na sA sB A B a) f). exact (snd IHh).
Qed.

Lemma whne_not_value_former Γ t :
  whne Σ Γ t -> value_former t = false.
Proof. intro h. exact (fst (normal_derivation_whne_value _ h)). Qed.

Lemma whne_not_mkApps_cofix Γ mfix idx args :
  whne Σ Γ (mkApps (tCoFix mfix idx) args) -> False.
Proof.
  intro h.
  pose proof (snd (normal_derivation_whne_value _ h)) as hh.
  unfold head_cofix in hh. rw head_mkApps in hh. cbn in hh. discriminate hh.
Qed.

(** * A fixpoint block applied to a spine steps one way only

    This is the one overlap that the value argument does not settle.  Nothing
    stops [dn_step_app] from stepping the function of a fixpoint application,
    so a fix redex with a nonempty spine steps BOTH by contracting the whole
    spine and by contracting the shorter one and reapplying the last
    argument.  The two reducts do agree, but only through
    [mkApps f (l ++ [x]) = mkApp x (mkApps f l)], so this is a computation
    and not a discrimination.

    The same induction yields the fact that makes the recursion terminate:
    a fixpoint application steps only once its recursive argument is there,
    so the spine is always longer than [narg]. *)
Definition fix_step_property (j : normalization_judgment) : Type :=
  match j with
  | nj_step _ t v =>
      forall mfix idx args narg fn,
        t = mkApps (tFix mfix idx) args ->
        unfold_fix mfix idx = Some (narg, fn) ->
        (narg < #|args|) *
        (is_constructor narg (map aa_arg args) = true -> v = mkApps fn args)
  | _ => unit
  end.

Lemma normal_derivation_step_fix j (h : certified_derivation Σ j) :
  fix_step_property j.
Proof.
  induction h; cbn [fix_step_property] in *; try exact tt.
  all: intros mfix' idx' args' narg' fn' hargs hunf.
  all: try head_absurd.
  - (* the contraction itself: the two spines are the same one *)
    apply mkApps_notApp_inj in hargs as [he <-]; [| reflexivity | reflexivity].
    noconf he. rw hunf in e. noconf e.
    split; [|reflexivity].
    apply nth_error_Some_length in e1. exact e1.
  - (* stepping the recursive argument: it is a constructor, and so a value *)
    apply mkApps_notApp_inj in hargs as [he <-]; [| reflexivity | reflexivity].
    noconf he.
    assert (eu : narg = narg' /\ fn = fn') by (rw hunf in e; now noconf e).
    destruct eu as [-> ->].
    split; [len; lia|].
    intro hc. exfalso.
    unfold is_constructor in hc.
    replace (nth_error (map aa_arg (pre ++ a :: suffix)) narg')
      with (Some a.(aa_arg)) in hc.
    2:{ rw map_app nth_error_app_ge; [len; lia|].
        replace (narg' - #|map aa_arg pre|) with 0 by (len; lia).
        reflexivity. }
    pose proof (step_not_value_former _ _ _ h) as hv.
    destruct a.(aa_arg); try discriminate hc; discriminate hv.
  - (* the congruence: the shorter spine carries the same contraction *)
    destruct args' as [|x args'] using rev_ind; [discriminate hargs|clear IHargs'].
    rw mkApps_app in hargs. cbn in hargs. unfold mkApp in hargs. noconf hargs.
    destruct (IHh _ _ _ _ _ eq_refl hunf) as [hlt heq].
    split; [len; lia|].
    intro hc.
    assert (hc' : is_constructor narg' (map aa_arg args') = true).
    { unfold is_constructor in *.
      rw map_app nth_error_app_lt in hc; [len; lia|]. exact hc. }
    rw (heq hc') mkApps_app. reflexivity.
Qed.

(** The companion statement for the OTHER fixpoint rule.  Stepping the
    recursive argument overlaps with [dn_step_app] the same way, and this
    time the two derivations really do contract the same redex at different
    spine lengths, so again the reducts have to be computed and not told
    apart.  Uniqueness of the inner step is taken as a hypothesis: in the
    determinism proof below it is exactly the induction hypothesis. *)
Definition fix_arg_step_property (j : normalization_judgment) : Type :=
  match j with
  | nj_step Γ t v =>
      forall mfix idx pre a suffix narg fn a',
        t = mkApps (tFix mfix idx) (pre ++ a :: suffix) ->
        unfold_fix mfix idx = Some (narg, fn) ->
        #|pre| = narg ->
        whred1 Σ Γ a.(aa_arg) a' ->
        (forall w, whred1 Σ Γ a.(aa_arg) w -> w = a') ->
        v = mkApps (tFix mfix idx)
              (pre ++ mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod)
                 a.(aa_dom) a.(aa_cod) a' :: suffix)
  | _ => unit
  end.

Lemma normal_derivation_step_fix_arg j (h : certified_derivation Σ j) :
  fix_arg_step_property j.
Proof.
  induction h; cbn [fix_arg_step_property] in *; try exact tt.
  all: intros mfix' idx' pre' a'' suffix' narg' fn' a3 hargs hunf hpre hstep huniq.
  all: try head_absurd.
  - (* the contraction: the recursive argument is a constructor, so a value *)
    exfalso.
    apply mkApps_notApp_inj in hargs as [he ->]; [| reflexivity | reflexivity].
    noconf he.
    assert (eu : narg = narg' /\ fn = fn') by (rw hunf in e; now noconf e).
    destruct eu as [-> ->].
    unfold is_constructor in e0.
    replace (nth_error (map aa_arg (pre' ++ a'' :: suffix')) narg')
      with (Some a''.(aa_arg)) in e0.
    2:{ rw map_app nth_error_app_ge; [len; lia|].
        replace (narg' - #|map aa_arg pre'|) with 0 by (len; lia).
        reflexivity. }
    pose proof (step_not_value_former _ _ _ hstep) as hv.
    destruct a''.(aa_arg); try discriminate e0; discriminate hv.
  - (* two argument steps: equal spine lengths align the two splittings *)
    apply mkApps_notApp_inj in hargs as [he hl]; [| reflexivity | reflexivity].
    noconf he.
    assert (eu : narg = narg' /\ fn = fn') by (rw hunf in e; now noconf e).
    destruct eu as [-> ->].
    apply app_inj_length_l in hl as [-> hl]; [|lia].
    noconf hl. now rw (huniq _ h).
  - (* the congruence: the same redex seen at a shorter spine *)
    destruct suffix' as [|y suf] using rev_ind; [|clear IHsuf].
    + (* nothing left of the recursive argument: the function cannot step *)
      exfalso.
      rw mkApps_app in hargs. cbn in hargs.
      unfold mkApp in hargs. noconf hargs.
      destruct (normal_derivation_step_fix _ h _ _ _ _ _ eq_refl hunf) as [hlt _].
      lia.
    + rw app_comm_cons app_assoc mkApps_app in hargs. cbn in hargs.
      unfold mkApp in hargs. noconf hargs.
      rw (IHh _ _ _ _ _ _ _ _ eq_refl hunf hpre hstep huniq).
      rw app_comm_cons app_assoc. symmetry. now rw mkApps_app.
Qed.


(** Which of the two fixpoint rules a step of a fix application used.  The
    application congruence hides the rule one spine down, so the premises
    that tell the two apart have to be propagated out of it; this is what
    lets a stuck fixpoint be told apart from a reducible one. *)
Definition fix_cases_property (j : normalization_judgment) : Type :=
  match j with
  | nj_step Γ t _ =>
      forall mfix idx args narg fn,
        t = mkApps (tFix mfix idx) args ->
        unfold_fix mfix idx = Some (narg, fn) ->
        ∑ a, (nth_error args narg = Some a) *
          ((∑ Targ, (typing Σ Γ a.(aa_arg) Targ)
                    * is_relevant typing Σ Γ Targ) *
           ((is_constructor narg (map aa_arg args) = true)
            + (∑ a', whred1 Σ Γ a.(aa_arg) a')))
  | _ => unit
  end.

Lemma normal_derivation_step_fix_cases j (h : certified_derivation Σ j) :
  fix_cases_property j.
Proof.
  induction h; cbn [fix_cases_property] in *; try exact tt.
  all: intros mfix' idx' args' narg' fn' hargs hunf.
  all: try head_absurd.
  - (* the contraction names the argument and its relevance itself *)
    apply mkApps_notApp_inj in hargs as [he <-]; [| reflexivity | reflexivity].
    noconf he.
    assert (eu : narg = narg' /\ fn = fn') by (rw hunf in e; now noconf e).
    destruct eu as [-> ->].
    exists a. split; [exact e1|]. split.
    + exists Targ. split; [exact t0|exact i].
    + left. exact e0.
  - (* the argument congruence names the step *)
    apply mkApps_notApp_inj in hargs as [he <-]; [| reflexivity | reflexivity].
    noconf he.
    assert (eu : narg = narg' /\ fn = fn') by (rw hunf in e; now noconf e).
    destruct eu as [-> ->].
    exists a. split.
    + rw nth_error_app_ge; [lia|].
      replace (narg' - #|pre|) with 0 by lia. reflexivity.
    + split; [exists Targ; split; [exact t|exact i]|].
      right. exists a'. exact h.
  - (* the shorter spine already reaches the recursive argument *)
    destruct args' as [|x args'] using rev_ind; [discriminate hargs|clear IHargs'].
    rw mkApps_app in hargs. cbn in hargs. unfold mkApp in hargs. noconf hargs.
    destruct (normal_derivation_step_fix _ h _ _ _ _ _ eq_refl hunf) as [hlt _].
    destruct (IHh _ _ _ _ _ eq_refl hunf) as [a [hnth [hrel hcase]]].
    exists a. split; [rw nth_error_app_lt; [lia|exact hnth]|].
    split; [exact hrel|].
    destruct hcase as [hc|hstep]; [left|right; exact hstep].
    unfold is_constructor in *.
    rw map_app nth_error_app_lt; [len; lia|]. exact hc.
Qed.

End StepValues.

(** A contraction and the congruence below it never both apply: the
    congruence asks the very subterm the contraction matched on to step, and
    that subterm is a value, or a cofixpoint applied to a spine. *)
Ltac step_absurd :=
  exfalso;
  match goal with
  | H : certified_derivation _ (nj_step _ (mkApps (tCoFix _ _) _) _) |- _ =>
      exact (step_not_mkApps_cofix _ _ _ _ _ H)
  | H : certified_derivation _ (nj_step _ _ _) |- _ =>
      pose proof (step_not_value_former _ _ _ H) as hvf; discriminate hvf
  end.

Section Complete.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

(** The two inputs completeness is conditional on, taken here so that they
    stand in the type of everything proved below.

    Normalization is needed at [cumul_Trans] alone: the rule carries only
    [is_closed_context] beside its two conversions, so the term in the middle
    occurs only as a term, and the induction hypothesis for the left half
    asks for a normal form of it that nothing else supplies.

    Property 1 is needed wherever two forms could differ at the head.  The
    eta side conditions on [dn_normal_neutral] already forbid a neutral at a
    product or at a record type, so the term level is largely covered; what
    is not is the TYPE level, where a sort has to be told from a product and
    from an inductive, and that is exactly type-constructor agreement. *)
Context (hNorm : DeepNormalizationIn Σ).
Context (hInj : Property1 Σ).

(** The goal.  Both normalizations are HYPOTHESES, so nothing here asserts
    that normal forms exist; what it asserts is that the comparison the
    algorithm runs cannot answer no to a conversion.  With
    [deep_normal_comparison_sound] this makes [normal_form_eqb] decide
    conversion on terms that normalize. *)
Definition DeepNormalComparisonComplete : Type :=
  forall Γ t u A n m nA mA s s',
    deep_normal Σ Γ t n A nA s ->
    deep_normal Σ Γ u m A mA s' ->
    cumulSpec0 typing Σ Γ Conv t u A ->
    normal_form_eqb Σ n m = true.

(** * Two facts the induction rests on, PROVED here and not assumed

    The first is that a weak-head step is deterministic.  Every reduction
    rule of the conversion contracts a redex, and the normalization of that
    redex begins by contracting it too, so the two meet as soon as the two
    contractions agree. *)

(** The two case contractions fix opposite relevances for the inductive they
    eliminate, so identifying the two declarations rules one of them out. *)
Lemma relevance_absurd {ind md id md' id'} :
  declared_inductive Σ ind md id -> declared_inductive Σ ind md' id' ->
  id.(ind_relevance) = Relevant -> id'.(ind_relevance) = Irrelevant -> False.
Proof.
  intros hd hd' hr hr'.
  pose proof hd as hdg. pose proof hd' as hdg'.
  unshelve eapply declared_inductive_to_gen in hdg, hdg'; tea.
  destruct (declared_inductive_inj hdg hdg') as [_ ->].
  rw hr in hr'. discriminate hr'.
Qed.

(** An [irrelevant_case_data] is not a proposition, but the four components
    the record derives everything from are a function of the node:
    [declared_inductive_inj] identifies the two declarations, and the
    one-constructor and one-branch conditions then pin the constructor and
    the branch.  Only the sort escapes, and that would need unicity of
    typing. *)
Lemma ic_components_unique {Γ ci p c brs}
    (d d' : irrelevant_case_data Σ Γ ci p c brs) :
  (ic_mdecl d' = ic_mdecl d) * (ic_idecl d' = ic_idecl d)
  * (ic_cdecl d' = ic_cdecl d) * (ic_branch d' = ic_branch d).
Proof.
  pose proof (ic_declared d) as hd. pose proof (ic_declared d') as hd'.
  pose proof hd as hdg. pose proof hd' as hdg'.
  unshelve eapply declared_inductive_to_gen in hdg, hdg'; tea.
  destruct (declared_inductive_inj hdg hdg') as [eMd eId].
  pose proof (ic_one_constructor d) as ec. pose proof (ic_one_constructor d') as ec'.
  rw eId ec in ec'. injection ec' as eCd.
  pose proof (ic_one_branch d) as eb. pose proof (ic_one_branch d') as eb'.
  (* [brs] occurs in the type of both records, so the two equations are
     composed rather than rewritten with *)
  assert (eBr : ic_branch d = ic_branch d')
    by (pose proof (eq_trans (eq_sym eb) eb') as ee; now injection ee).
  now repeat split.
Qed.

(** Hence everything the two contractions of an irrelevant case compare or
    produce agrees. *)
Lemma ic_reduct_unique {Γ ci p c brs}
    (d d' : irrelevant_case_data Σ Γ ci p c brs) :
  ic_reduct d = ic_reduct d'.
Proof.
  destruct (ic_components_unique d d') as [[[eMd eId] eCd] eBr].
  unfold ic_reduct. rw eMd eCd eBr. reflexivity.
Qed.

Lemma ic_context_unique {Γ ci p c brs}
    (d d' : irrelevant_case_data Σ Γ ci p c brs) :
  ic_context d = ic_context d'.
Proof.
  destruct (ic_components_unique d d') as [[[eMd eId] eCd] eBr].
  unfold ic_context. rw eMd eId eCd eBr. reflexivity.
Qed.

Lemma ic_left_unique {Γ ci p c brs}
    (d d' : irrelevant_case_data Σ Γ ci p c brs) :
  ic_left d = ic_left d'.
Proof.
  destruct (ic_components_unique d d') as [[[eMd eId] eCd] eBr].
  unfold ic_left. rw eMd eId eCd eBr. reflexivity.
Qed.

Lemma ic_right_unique {Γ ci p c brs}
    (d d' : irrelevant_case_data Σ Γ ci p c brs) :
  ic_right d = ic_right d'.
Proof.
  destruct (ic_components_unique d d') as [[[eMd eId] eCd] eBr].
  unfold ic_right. rw eMd eId eCd eBr. reflexivity.
Qed.

(** Inducting on the first derivation settles the two fixpoint rules
    outright, by the two lemmas of the previous section.  Inverting the
    second derivation in the remaining cases leaves, after
    [step_not_value_former] and [step_not_mkApps_cofix] have run, one rule
    against itself, where a lookup decides the reduct, and the relevant case
    rules against the irrelevant one, told apart by [ind_relevance] once
    [declared_inductive_inj] has identified the two declarations, which is
    where [wf] enters. *)
(** The two case contractions never both apply: [dn_iota] and [dn_step_case]
    fix the eliminated inductive to [Relevant] and [irrelevant_case_data] to
    [Irrelevant], so identifying the two declarations rules one of them out. *)
Ltac relevance_clash :=
  exfalso;
  match goal with
  | Hd : declared_inductive _ _ _ ?id, Hr : ind_relevance ?id = Relevant,
    D : irrelevant_case_data _ _ _ _ _ _ |- _ =>
      exact (relevance_absurd Hd (ic_declared D) Hr (ic_relevance D))
  end.

(** Two cofixpoint unfoldings of one scrutinee: align the spines, and the
    two [unfold_cofix] equations then agree. *)
Ltac cofix_spine_inj :=
  match goal with
  | H : mkApps (tCoFix _ _) _ = mkApps (tCoFix _ _) _ |- _ =>
      apply mkApps_notApp_inj in H as [he <-]; [| reflexivity | reflexivity];
      noconf he
  end.

Definition step_unique_property (j : normalization_judgment) : Type :=
  match j with
  | nj_step Γ t u => forall v, whred1 Σ Γ t v -> u = v
  | _ => unit
  end.

Lemma normal_derivation_step_unique j (h : certified_derivation Σ j) :
  step_unique_property j.
Proof.
  induction h; cbn [step_unique_property] in *; try exact tt.
  all: intros v hv.
  (* the two fixpoint rules read their reduct off the SECOND derivation and
     need no inversion at all *)
  10:{ symmetry.
       exact (snd (normal_derivation_step_fix _ hv _ _ _ _ _ eq_refl e) e0). }
  10:{ symmetry.
       exact (normal_derivation_step_fix_arg _ hv _ _ _ _ _ _ _ _
                eq_refl e e0 h (fun w hw => eq_sym (IHh w hw))). }
  all: depelim hv.
  all: try reflexivity.
  all: try head_absurd.
  all: try step_absurd.
  all: try relevance_clash.
  (* one rule against itself: a lookup, or the induction hypothesis, decides
     the reduct *)
  all: try (now f_equal; congruence).
  all: try (now f_equal; eauto).
  all: try (now apply ic_reduct_unique).
  all: try (now cofix_spine_inj; f_equal; congruence).
  - (* two unfoldings of one constant *)
    pose proof d as dg. pose proof d0 as dg0.
    unshelve eapply declared_constant_to_gen in dg, dg0; tea.
    rw (declared_constant_inj _ _ dg dg0) in e. rw e in e0. now noconf e0.
  - (* the application congruence against the fixpoint contraction: put the
       congruence back together and let the spine lemma read the reduct *)
    assert (hfull : whred1 Σ Γ (tApp na sA sB A B f a)
        (tApp na sA sB A B f' a)) by now constructor.
    exact (snd (normal_derivation_step_fix _ hfull _ _ _ _ _ H e) e0).
  - (* the application congruence against the argument congruence: either the
       shorter spine no longer reaches the recursive argument, and then it
       cannot step, or it does and the induction hypothesis applies to it *)
    destruct suffix as [|y suf] using rev_ind; [|clear IHsuf].
    + exfalso.
      rw mkApps_app in H. cbn in H. unfold mkApp in H. noconf H.
      destruct (normal_derivation_step_fix _ h _ _ _ _ _ eq_refl e) as [hlt _].
      lia.
    + rw app_comm_cons app_assoc mkApps_app in H. cbn in H.
      unfold mkApp in H. noconf H.
      assert (hshort : whred1 Σ Γ (mkApps (tFix mfix idx) (pre ++ a0 :: suf))
          (mkApps (tFix mfix idx) (pre ++ mk_app_annot a0.(aa_name)
             a0.(aa_sdom) a0.(aa_scod) a0.(aa_dom) a0.(aa_cod) a' :: suf)))
        by (eapply dn_fix_arg; eassumption).
      rw (IHh _ hshort) app_comm_cons app_assoc. symmetry. now rw mkApps_app.
Qed.

Lemma weak_head_step_unique Γ t u v :
  whred1 Σ Γ t u -> whred1 Σ Γ t v -> u = v.
Proof. intro h. exact (normal_derivation_step_unique _ h v). Qed.

(** * Weak-head reduction to a normal form is deterministic

    The second fact.  It is stated over the assumption that a weak-head
    normal form does not step, because that assumption is not available
    yet: it is proved only by the induction of the next section, which in
    turn uses this lemma.  On a value former the assumption is already
    discharged by [step_not_value_former], so what it really asks about is
    a neutral. *)
Definition whne_no_step : Type :=
  forall Γ t u, whne Σ Γ t -> whred1 Σ Γ t u -> False.

Definition whnf_no_step : Type :=
  forall Γ t u, whnf Σ Γ t -> whred1 Σ Γ t u -> False.

Lemma whnf_no_step_of_whne : whne_no_step -> whnf_no_step.
Proof.
  intros hne Γ t u h hs. depelim h; [now eapply hne|..].
  all: pose proof (step_not_value_former _ _ _ hs) as hv; discriminate hv.
Qed.

Definition red_whnf_property (j : normalization_judgment) : Type :=
  match j with
  | nj_red Γ t u =>
      whnf Σ Γ u ->
      forall v, whred Σ Γ t v ->
        whnf Σ Γ v -> u = v
  | _ => unit
  end.

Lemma normal_derivation_red_whnf (hnf : whnf_no_step) j
    (h : certified_derivation Σ j) : red_whnf_property j.
Proof.
  induction h; cbn [red_whnf_property] in *; try exact tt.
  - (* the empty reduction: the other one cannot have taken a step *)
    intros hw x hx hwx. depelim hx; [reflexivity|].
    exfalso. exact (hnf _ _ _ hw hx1).
  - (* a step: determinism aligns the two, and the tails agree *)
    intros hw x hx hwx. depelim hx.
    + exfalso. exact (hnf _ _ _ hwx h1).
    + rw (weak_head_step_unique _ _ _ _ h1 hx1) in IHh2.
      exact (IHh2 hw _ hx2 hwx).
Qed.

Lemma red_whnf_unique (hnf : whnf_no_step) Γ t u v :
  whred Σ Γ t u -> whnf Σ Γ u ->
  whred Σ Γ t v -> whnf Σ Γ v ->
  u = v.
Proof.
  intros h hw h' hw'.
  exact (normal_derivation_red_whnf hnf _ h hw v h' hw').
Qed.

(** A local form of reduction determinism is needed by the simultaneous
    uniqueness induction.  That induction knows that its particular two
    endpoints cannot step, before it has established [whnf_no_step] for every
    derivation. *)
Definition red_unique_local_property (j : normalization_judgment) : Type :=
  match j with
  | nj_red Γ t u =>
      (forall w, whred1 Σ Γ u w -> False) ->
      forall v, whred Σ Γ t v ->
      (forall w, whred1 Σ Γ v w -> False) -> u = v
  | _ => unit
  end.

Lemma normal_derivation_red_unique_local j
    (h : certified_derivation Σ j) : red_unique_local_property j.
Proof.
  induction h; cbn [red_unique_local_property] in *; try exact tt.
  - intros hu v hv hnv. depelim hv; [reflexivity|].
    exfalso. exact (hu _ hv1).
  - intros hu x hv hnv. depelim hv.
    + exfalso. exact (hnv _ h1).
    + rw (weak_head_step_unique _ _ _ _ h1 hv1) in IHh2.
      exact (IHh2 hu x hv2 hnv).
Qed.

Lemma red_whnf_unique_local Γ t u v :
  whred Σ Γ t u ->
  (forall w, whred1 Σ Γ u w -> False) ->
  whred Σ Γ t v ->
  (forall w, whred1 Σ Γ v w -> False) ->
  u = v.
Proof.
  intros h hu hv hnv.
  exact (normal_derivation_red_unique_local _ h hu v hv hnv).
Qed.

Lemma red_type_representative_unique_local Γ A X Y s s' :
  deep_red_type Σ Γ A X s ->
  (forall w, whred1 Σ Γ X w -> False) ->
  deep_red_type Σ Γ A Y s' ->
  (forall w, whred1 Σ Γ Y w -> False) -> X = Y.
Proof.
  intros h hn h' hn'. depelim h. depelim h'.
  eapply red_whnf_unique_local; eassumption.
Qed.

Lemma red_term_representative_unique_local Γ t X Y A B s s' :
  deep_red_term Σ Γ t X A s ->
  (forall w, whred1 Σ Γ X w -> False) ->
  deep_red_term Σ Γ t Y B s' ->
  (forall w, whred1 Σ Γ Y w -> False) -> X = Y.
Proof.
  intros h hn h' hn'. depelim h. depelim h'.
  eapply red_whnf_unique_local; eassumption.
Qed.

Lemma red_type_representative_unique_of_no_step (hnf : whnf_no_step)
    Γ A X Y s s' :
  deep_red_type Σ Γ A X s ->
  deep_red_type Σ Γ A Y s' -> X = Y.
Proof.
  intros h h'. depelim h. depelim h'.
  eapply red_whnf_unique; eassumption.
Qed.


(** * Two sorts of one type agree

    [typing_unique] joins any two types of a term by a chain of conversion
    steps, so the sorts one type can be given are joined by a chain whose
    endpoints are sorts.  Reading a sort comparison off such a chain is what
    follows, and it uses both inputs: normalization exposes a weak-head
    normal form at each intermediate point, and Property 1 says that a
    weak-head normal type convertible to a sort IS a sort.

    The obstacle is that successive steps of a chain carry different sort
    indices, and two conversions at different indices do not compose.  What
    makes them compose is that the two indices are two TYPES OF ONE TERM, so
    unicity of typing joins them as well, one level up. *)
Lemma retype_conv_at_sorts {Γ X r s} :
  typing Σ Γ X (tSort r) -> typing Σ Γ X (tSort s) ->
  forall pb t u, cumulSpec0 typing Σ Γ pb t u (tSort r) ->
    cumulSpec0 typing Σ Γ pb t u (tSort s).
Proof.
  intros h h' pb t u hc.
  exact (conversion_along_cumul_path Γ pb t u _ _
    (typing_unique_path wfΣ Γ X _ _ h h') hc).
Qed.

(** A sort does not reduce, so a reduction out of one is the empty one. *)
Lemma red_from_value_former Γ t u :
  value_former t = true -> whred Σ Γ t u -> u = t.
Proof.
  intros hv h. depelim h; [reflexivity|].
  exfalso. pose proof (step_not_value_former _ _ _ h1) as hs.
  congruence.
Qed.

Lemma red_from_sort {Γ s X} :
  whred Σ Γ (tSort s) X -> X = tSort s.
Proof.
  intro h. exact (red_from_value_former Γ (tSort s) X eq_refl h).
Qed.

(** The weak-head normal form of a type, with the conversion to it read at
    the sort the type was normalized at.  Normalization is stated for a term
    at a type, so a type is normalized as a term at its sort, and the sort
    of a sort is never [sProp], which is what rules out the proof rule. *)
Lemma type_whnf_at {Γ A s} (hA : typing Σ Γ A (tSort s)) :
  ∑ A', whnf Σ Γ A' *
        cumulSpec0 typing Σ Γ Conv A A' (tSort s).
Proof.
  assert (hS : typing Σ Γ (tSort s) (tSort (Sort.super s))).
  { apply type_Sort; [exact (typing_wf_local hA)|exact (typing_wf_sort _ hA)]. }
  destruct (deep_type_normalization_in hA hS) as [nA [n hd]].
  destruct s; depelim hd.
  all: match goal with
       | H : certified_derivation Σ (nj_red_type _ (tSort _) _ _) |- _ =>
           depelim H
       end.
  all: match goal with
       | H : certified_derivation Σ (nj_red _ (tSort _) _) |- _ =>
           pose proof (red_from_sort H) as ->
       end.
  all: match goal with
       | H : certified_derivation Σ (nj_red_term _ _ _ _ _) |- _ => depelim H
       end.
  all: (exists t'; split; eassumption).
Qed.

(** Property 1 at a sort: a weak-head normal type convertible to a sort is
    one, and the two sorts are comparable. *)
Lemma whnf_conv_sort {Γ X s0 r} :
  whnf Σ Γ X ->
  cumulSpec0 typing Σ Γ Conv (tSort s0) X (tSort r) ->
  ∑ sx, (X = tSort sx) * compare_sort Σ Conv s0 sx.
Proof.
  intros hw hc.
  destruct (cumul_typing wfΣ Γ Conv _ _ _ hc) as [h0 hX].
  pose proof (hInj Γ Conv (tSort s0) X r r r
    (dn_whnf_sort Σ Γ s0) hw h0 hX hc) as ag.
  depelim ag.
  - (* the sort case is the only one a sort on the left allows *)
    exists s'. split; [reflexivity|exact c].
  - exfalso. pose proof (whne_not_value_former _ _ w) as hv. discriminate hv.
Qed.

(** The invariant carried along a chain: the point is convertible to a sort
    that compares with the one the chain started from. *)
Definition sort_reach Γ (s0 : sort) (X : term) : Type :=
  ∑ sx r, (typing Σ Γ X (tSort r)
           * cumulSpec0 typing Σ Γ Conv X (tSort sx) (tSort r))
          * compare_sort Σ Conv s0 sx.

Lemma sort_reach_step {Γ s0 X Y} :
  sort_reach Γ s0 X -> cstep Σ Γ X Y -> sort_reach Γ s0 Y.
Proof.
  intros (sx & r & (hXr & hXs) & c0) [s hst].
  destruct (cumul_typing wfΣ Γ Conv _ _ _ hst) as [hXsort hYsort].
  (* move the invariant's conversion to the index this step uses *)
  pose proof (retype_conv_at_sorts hXr hXsort Conv _ _ hXs) as hXs'.
  destruct (type_whnf_at hYsort) as [Y' [hwY' hYY']].
  pose proof (typing_closed_context hXsort) as hcl.
  assert (hc : cumulSpec0 typing Σ Γ Conv (tSort sx) Y' (tSort s)).
  { exact (cumul_Trans typing Σ Γ Conv (tSort sx) Y Y' (tSort s) hcl
      (cumul_Trans typing Σ Γ Conv (tSort sx) X Y (tSort s) hcl
        (cumul_Sym typing Σ Γ Conv X (tSort sx) (tSort s) hXs') hst)
      hYY'). }
  destruct (whnf_conv_sort hwY' hc) as [sy [-> csy]].
  exists sy, s. split; [split|].
  - exact hYsort.
  - exact hYY'.
  - etransitivity; eassumption.
Qed.

Lemma chain_sort_reach {Γ s0 X Z} :
  sort_reach Γ s0 X -> Chain Σ Γ X Z -> sort_reach Γ s0 Z.
Proof.
  intros hr ch. induction ch as [X|X Y Z st ch IH] in hr |- *.
  - exact hr.
  - exact (IH (sort_reach_step hr st)).
Qed.

(** Hence the endpoints of a chain between sorts compare. *)
Theorem chain_sorts {Γ s0 S} :
  Chain Σ Γ (tSort s0) (tSort S) -> compare_sort Σ Conv s0 S.
Proof.
  intro ch. depelim ch; [reflexivity|].
  (* the first step gives the invariant, the rest transports it *)
  destruct c as [s hst].
  destruct (cumul_typing wfΣ Γ Conv _ _ _ hst) as [h0 hY].
  destruct (type_whnf_at hY) as [Y' [hwY' hYY']].
  assert (hc : cumulSpec0 typing Σ Γ Conv (tSort s0) Y' (tSort s)).
  { exact (cumul_Trans typing Σ Γ Conv (tSort s0) Y Y' (tSort s)
      (typing_closed_context h0) hst hYY'). }
  destruct (whnf_conv_sort hwY' hc) as [sy [-> csy]].
  assert (hr : sort_reach Γ s0 Y).
  { exists sy, s. split; [split|exact csy].
    - exact hY.
    - exact hYY'. }
  destruct (chain_sort_reach hr ch) as (sx & r & (hSr & hSx) & c0).
  (* at the far end the point IS a sort, so one last use of Property 1 *)
  destruct (whnf_conv_sort (dn_whnf_sort Σ Γ sx) hSx) as [s' [e cS]].
  noconf e. etransitivity; [exact c0|]. symmetry. exact cS.
Qed.

(** What the induction on normal derivations needs: a type has at most one
    sort.  Unicity of typing supplies the chain, and the theorem above reads
    the comparison off it. *)
Theorem sort_of_type_unique {Γ A s s'} :
  typing Σ Γ A (tSort s) -> typing Σ Γ A (tSort s') ->
  compare_sort Σ Conv s s'.
Proof.
  intros h h'. exact (chain_sorts (typing_unique wfΣ Γ A _ _ h h')).
Qed.


(** The two forms sort uniqueness is used in.  Each is what separates one
    pair of rules that would otherwise both apply to the same term. *)
Lemma compare_sort_relevance pb s s' :
  compare_sort Σ pb s s' -> relevance_of_sort s = relevance_of_sort s'.
Proof. destruct pb, s, s'; cbn; try now idtac. Qed.

Lemma compare_sort_is_prop pb s s' :
  compare_sort Σ pb s s' -> Sort.is_prop s = Sort.is_prop s'.
Proof. destruct pb, s, s'; cbn; try now idtac. Qed.

(** A term whose type lives in [sProp] is read as a proof and one whose type
    does not is read through its head, so [dn_normal_proof] and
    [dn_normal_red] never both apply. *)
Lemma sort_is_prop_unique {Γ A s s'} :
  typing Σ Γ A (tSort s) -> typing Σ Γ A (tSort s') ->
  Sort.is_prop s = Sort.is_prop s'.
Proof.
  intros h h'. exact (compare_sort_is_prop _ _ _ (sort_of_type_unique h h')).
Qed.

(** A fixpoint contracts at a relevant recursive argument and is stuck at an
    irrelevant one, so [dn_fix] and [dn_whne_fix_irrel] never both apply. *)
Lemma relevance_not_irrelevance {Γ A} :
  is_relevant typing Σ Γ A -> is_irrelevant typing Σ Γ A -> False.
Proof.
  intros [s [hs hr]] [s' [hs' hr']].
  pose proof (compare_sort_relevance _ _ _ (sort_of_type_unique hs hs')) as e.
  congruence.
Qed.



(** Along a chain, consecutive steps share their middle point, so the sorts
    the steps are indexed by all compare; hence the sorts of the two ends
    compare, even though the ends are not sorts themselves. *)
Lemma chain_sort_indices {Γ A B s s'} :
  Chain Σ Γ A B -> typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort s') ->
  compare_sort Σ Conv s s'.
Proof.
  intro ch. induction ch as [A|A X B [r st] ch IH] in s, s' |- *; intros hA hB.
  - exact (sort_of_type_unique hA hB).
  - destruct (cumul_typing wfΣ Γ Conv _ _ _ st) as [hAr hXr].
    etransitivity; [exact (sort_of_type_unique hA hAr)|].
    exact (IH _ _ hXr hB).
Qed.

(** Relevance is therefore a property of a TERM and not of the type it is
    read at, which is the form the fixpoint rules need: [dn_fix] fixes the
    recursive argument's type as relevant and [dn_whne_fix_irrel] fixes it
    as irrelevant, but the two rules need not name the same type. *)
Lemma term_relevance_unique {Γ t A B} :
  typing Σ Γ t A -> typing Σ Γ t B ->
  is_relevant typing Σ Γ A -> is_irrelevant typing Σ Γ B -> False.
Proof.
  intros ht ht' [s [hs hr]] [s' [hs' hr']].
  pose proof (chain_sort_indices (typing_unique wfΣ Γ t A B ht ht') hs hs') as c.
  pose proof (compare_sort_relevance _ _ _ c) as e. congruence.
Qed.

(** * A weak-head neutral does not step

    The only overlap needing a uniqueness argument is the irrelevant case:
    [dn_whne_case_irrel] records unequal branch type forms, while
    [dn_iota_irrel] contracts when those forms compare equal.  The no-step
    proof below assumes only consistency of this guard.  Type uniqueness
    implies guard consistency, and the simultaneous induction can prove
    it locally from the two type-normalization premises. *)
Definition TypeNormalUnique : Type :=
  forall Γ A nA mA s s',
    deep_type Σ Γ A nA s ->
    deep_type Σ Γ A mA s' ->
    normal_form_eqb Σ nA mA = true.

Lemma irrelevant_case_guard_unique_local
    {Γ ci p c brs} (d d' : irrelevant_case_data Σ Γ ci p c brs)
    nl nr nl' nr' :
  (forall m s', deep_type Σ (ic_context d) (ic_left d) m s' ->
    normal_form_eqb Σ nl m = true) ->
  (forall m s', deep_type Σ (ic_context d) (ic_right d) m s' ->
    normal_form_eqb Σ nr m = true) ->
  deep_type Σ (ic_context d') (ic_left d') nl' d'.(ic_sort) ->
  deep_type Σ (ic_context d') (ic_right d') nr' d'.(ic_sort) ->
  normal_form_eqb Σ nl nr = normal_form_eqb Σ nl' nr'.
Proof.
  intros luniq runiq hl' hr'.
  rw (ic_context_unique d' d) (ic_left_unique d' d) in hl'.
  rw (ic_context_unique d' d) (ic_right_unique d' d) in hr'.
  exact (normal_form_eqb_compat _ _ _ _ _
    (luniq _ _ hl') (runiq _ _ hr')).
Qed.

Definition IrrelevantCaseGuardConsistent : Type :=
  forall Γ ci p c brs
    (d d' : irrelevant_case_data Σ Γ ci p c brs) nl nr nl' nr',
    deep_type Σ (ic_context d) (ic_left d) nl d.(ic_sort) ->
    deep_type Σ (ic_context d) (ic_right d) nr d.(ic_sort) ->
    deep_type Σ (ic_context d') (ic_left d') nl' d'.(ic_sort) ->
    deep_type Σ (ic_context d') (ic_right d') nr' d'.(ic_sort) ->
    normal_form_eqb Σ nl nr = normal_form_eqb Σ nl' nr'.

Lemma irrelevant_case_guard_unique (huniq : TypeNormalUnique) :
    IrrelevantCaseGuardConsistent.
Proof.
  intros Γ ci p c brs d d' nl nr nl' nr' hl hr hl' hr'.
  eapply irrelevant_case_guard_unique_local; [| |exact hl'|exact hr'];
    intros m s' hm;
    eapply huniq; eassumption.
Qed.

Lemma irrelevant_iota_not_whne_local
    {Γ ci p c brs} (d : irrelevant_case_data Σ Γ ci p c brs)
    nl nr :
  (forall m s', deep_type Σ (ic_context d) (ic_left d) m s' ->
    normal_form_eqb Σ nl m = true) ->
  (forall m s', deep_type Σ (ic_context d) (ic_right d) m s' ->
    normal_form_eqb Σ nr m = true) ->
  normal_form_eqb Σ nl nr = true ->
  whne Σ Γ (tCase ci p c brs) -> False.
Proof.
  intros luniq runiq eguard hw.
  depelim hw.
  all: try (exact (relevance_absurd d0 (ic_declared d) e
    (ic_relevance d))).
  all: try (pose proof (ic_one_branch d) as eb; congruence).
  all: try head_absurd.
  pose proof (irrelevant_case_guard_unique_local d d0
    nl nr nl0 nr0 luniq runiq hw1 hw2) as eg.
  congruence.
Qed.

Lemma irrelevant_iota_not_whnf_local
    {Γ ci p c brs} (d : irrelevant_case_data Σ Γ ci p c brs)
    nl nr :
  (forall m s', deep_type Σ (ic_context d) (ic_left d) m s' ->
    normal_form_eqb Σ nl m = true) ->
  (forall m s', deep_type Σ (ic_context d) (ic_right d) m s' ->
    normal_form_eqb Σ nr m = true) ->
  normal_form_eqb Σ nl nr = true ->
  whnf Σ Γ (tCase ci p c brs) -> False.
Proof.
  intros luniq runiq eguard hw. depelim hw.
  - exact (irrelevant_iota_not_whne_local d nl nr
      luniq runiq eguard hw).
Qed.

Lemma irrelevant_case_stuck_no_step_local
    {Γ ci p c brs} (d : irrelevant_case_data Σ Γ ci p c brs)
    nl nr :
  (forall m s', deep_type Σ (ic_context d) (ic_left d) m s' ->
    normal_form_eqb Σ nl m = true) ->
  (forall m s', deep_type Σ (ic_context d) (ic_right d) m s' ->
    normal_form_eqb Σ nr m = true) ->
  normal_form_eqb Σ nl nr = false ->
  forall u, whred1 Σ Γ (tCase ci p c brs) u -> False.
Proof.
  intros luniq runiq eguard u hs. depelim hs.
  all: try relevance_clash.
  all: try head_absurd.
  pose proof (irrelevant_case_guard_unique_local d d0
    nl nr nl0 nr0 luniq runiq hs1 hs2) as eg.
  congruence.
Qed.

Lemma relevant_iota_not_whnf
    Γ ci p k u args brs md id :
  declared_inductive Σ ci.(ci_ind) md id ->
  id.(ind_relevance) = Relevant ->
  whnf Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) ->
  False.
Proof.
  intros hd hr hw. depelim hw.
  depelim hw.
  all: try (pose proof (whne_not_value_former _ _ hw) as hv;
    discriminate hv).
  all: try (exact (relevance_absurd hd (ic_declared d) hr
    (ic_relevance d))).
  all: try (exact (relevance_absurd hd d hr e)).
  all: try head_absurd.
Qed.

Lemma constructor_projection_not_whnf Γ p u pars s u' args :
  whnf Σ Γ (tProj p u pars s
    (tConstruct p.(proj_ind) 0 u' args)) -> False.
Proof.
  intro hw. depelim hw. depelim hw.
  all: try (pose proof (whne_not_value_former _ _ hw) as hv;
    discriminate hv).
  all: try head_absurd.
Qed.

Lemma cofix_projection_not_whnf Γ p u pars s mfix idx args :
  whnf Σ Γ (tProj p u pars s (mkApps (tCoFix mfix idx) args)) -> False.
Proof.
  intro hw. depelim hw. depelim hw.
  all: try (now eapply whne_not_mkApps_cofix; eassumption).
  all: try head_absurd.
Qed.

Lemma relevant_cofix_case_not_whnf
    Γ ci p mfix idx args brs md id :
  declared_inductive Σ ci.(ci_ind) md id ->
  id.(ind_relevance) = Relevant ->
  whnf Σ Γ (tCase ci p (mkApps (tCoFix mfix idx) args) brs) -> False.
Proof.
  intros hd hr hw. depelim hw. depelim hw.
  all: try (now eapply whne_not_mkApps_cofix; eassumption).
  all: try (exact (relevance_absurd hd (ic_declared d) hr
    (ic_relevance d))).
  all: try (exact (relevance_absurd hd d hr e)).
  all: try head_absurd.
Qed.

Lemma relevant_case_not_whnf_of_scrutinee
    Γ ci p c brs md id :
  declared_inductive Σ ci.(ci_ind) md id ->
  id.(ind_relevance) = Relevant ->
  (whnf Σ Γ c -> False) ->
  whnf Σ Γ (tCase ci p c brs) -> False.
Proof.
  intros hd hr hc hw. depelim hw. depelim hw.
  all: try (exact (relevance_absurd hd (ic_declared d) hr
    (ic_relevance d))).
  all: try (exact (relevance_absurd hd d hr e)).
  all: try (exact (hc (dn_whnf_ne Σ Γ c hw))).
  all: try head_absurd.
Qed.

Lemma projection_not_whnf_of_scrutinee Γ p u pars s c :
  (whnf Σ Γ c -> False) ->
  whnf Σ Γ (tProj p u pars s c) -> False.
Proof.
  intros hc hw. depelim hw. depelim hw.
  all: try (exact (hc (dn_whnf_ne Σ Γ c hw))).
  all: try head_absurd.
Qed.

Lemma beta_not_whnf Γ na sa sb A B na' sa' sb' A' B' b a :
  whnf Σ Γ (tApp na sa sb A B (tLambda na' sa' sb' A' B' b) a) -> False.
Proof.
  intro hw. depelim hw. depelim hw.
  all: try (pose proof (whne_not_value_former _ _ hw) as hv;
    discriminate hv).
  all: try head_absurd.
Qed.

Lemma zeta_not_whnf Γ na sb b B t T :
  whnf Σ Γ (tLetIn na sb b B t T) -> False.
Proof.
  intro hw. depelim hw. depelim hw.
  all: try head_absurd.
Qed.

Lemma application_whnf_function Γ na sa sb A B f a :
  whnf Σ Γ (tApp na sa sb A B f a) -> whnf Σ Γ f.
Proof.
  intro hw. depelim hw. depelim hw.
  - exact (dn_whnf_ne Σ Γ f hw).
  - pose proof (mkApps_tApp_inj (tFix mfix idx) args
      (mk_app_annot na sa sb A B a) f eq_refl (eq_sym H)) as [-> _].
    apply dn_whnf_ne. eapply dn_whne_fix_short; [exact e|].
    apply nth_error_None. apply nth_error_None in e0.
    rw length_map in e0. rw length_map removelast_length. lia.
  - pose proof (mkApps_tApp_inj (tFix mfix idx) args
      (mk_app_annot na sa sb A B a) f eq_refl (eq_sym H)) as [-> _].
    destruct (nth_error (removelast args) narg) as [a1|] eqn:ea1.
    + pose proof (nth_error_removelast ea1) as ea.
      rw nth_error_map ea in e0. cbn in e0. noconf e0.
      apply dn_whnf_ne. eapply dn_whne_fix_stuck; [exact e| |exact hw].
      rw nth_error_map ea1. reflexivity.
    + apply dn_whnf_ne. eapply dn_whne_fix_short; [exact e|].
      rw nth_error_map ea1. reflexivity.
  - pose proof (mkApps_tApp_inj (tFix mfix idx) args
      (mk_app_annot na sa sb A B a) f eq_refl (eq_sym H)) as [-> _].
    destruct (nth_error (removelast args) narg) as [a1|] eqn:ea1.
    + pose proof (nth_error_removelast ea1) as ea.
      rw ea in e0. noconf e0.
      apply dn_whnf_ne. eapply dn_whne_fix_irrel; eassumption.
    + apply dn_whnf_ne. eapply dn_whne_fix_short; [exact e|].
      rw nth_error_map ea1. reflexivity.
Qed.

Lemma application_not_whnf_of_function Γ na sa sb A B f a :
  (whnf Σ Γ f -> False) ->
  whnf Σ Γ (tApp na sa sb A B f a) -> False.
Proof.
  intros hf hw. exact (hf (application_whnf_function _ _ _ _ _ _ _ _ hw)).
Qed.

Lemma delta_not_whnf Γ c u decl body :
  declared_constant Σ c decl -> decl.(cst_body) = Some body ->
  whnf Σ Γ (tConst c u) -> False.
Proof.
  intros hd hb hw. depelim hw. depelim hw.
  all: try head_absurd.
  pose proof hd as dg. pose proof d as dg0.
  unshelve eapply declared_constant_to_gen in dg, dg0; tea.
  rw (declared_constant_inj _ _ dg dg0) in hb. congruence.
Qed.

Lemma fix_contraction_not_whnf Γ mfix idx args narg fn a Targ :
  unfold_fix mfix idx = Some (narg, fn) ->
  is_constructor narg (map aa_arg args) = true ->
  nth_error args narg = Some a ->
  typing Σ Γ a.(aa_arg) Targ ->
  is_relevant typing Σ Γ Targ ->
  whnf Σ Γ (mkApps (tFix mfix idx) args) -> False.
Proof.
  intros hunf hcon hnth harg hrel hw. depelim hw.
  all: try (depelim hw).
  all: try head_absurd.
  all: try discriminate.
  - apply (f_equal head) in H.
    rw head_mkApps (head_tapp (mk_app_annot na sA sB A B a0) f) in H.
    unfold isFixApp in e. rw -H in e. discriminate e.
  - replace (tFix mfix0 idx0) with (mkApps (tFix mfix0 idx0) []) in H
      by reflexivity.
    apply mkApps_notApp_inj in H as [he ha];
      [|reflexivity|reflexivity].
    noconf he. subst args. rw nth_error_nil in hnth. discriminate hnth.
  - apply mkApps_notApp_inj in H as [he ha];
      [|reflexivity|reflexivity].
    noconf he. try subst args0. rw hunf in e. noconf e.
    rw nth_error_map hnth in e0. discriminate e0.
  - apply mkApps_notApp_inj in H as [he ha];
      [|reflexivity|reflexivity].
    noconf he. try subst args0. rw hunf in e. noconf e.
    rw nth_error_map hnth in e0. noconf e0.
    unfold is_constructor in hcon. rw nth_error_map hnth in hcon.
    cbn in hcon.
    pose proof (whne_not_value_former _ _ hw) as hv.
    pose proof (isConstruct_app_value_former _ hcon) as hc.
    congruence.
  - apply mkApps_notApp_inj in H as [he ha];
      [|reflexivity|reflexivity].
    noconf he. try subst args0. rw hunf in e. noconf e.
    rw hnth in e0. noconf e0.
    exact (term_relevance_unique harg t hrel i).
Qed.

Lemma fix_argument_not_whnf Γ mfix idx pre a suffix narg fn Targ :
  unfold_fix mfix idx = Some (narg, fn) ->
  #|pre| = narg ->
  typing Σ Γ a.(aa_arg) Targ ->
  is_relevant typing Σ Γ Targ ->
  (whnf Σ Γ a.(aa_arg) -> False) ->
  whnf Σ Γ (mkApps (tFix mfix idx) (pre ++ a :: suffix)) -> False.
Proof.
  intros hunf hpre harg hrel hstep hw. depelim hw.
  all: try (depelim hw).
  all: try head_absurd.
  all: try discriminate.
  - apply (f_equal head) in H.
    rw head_mkApps (head_tapp (mk_app_annot na sA sB A B a0) f) in H.
    unfold isFixApp in e. rw -H in e. discriminate e.
  - replace (tFix mfix0 idx0) with (mkApps (tFix mfix0 idx0) []) in H
      by reflexivity.
    apply mkApps_notApp_inj in H as [he ha];
      [|reflexivity|reflexivity].
    destruct pre; discriminate ha.
  - apply mkApps_notApp_inj in H as [he ha];
      [|reflexivity|reflexivity].
    noconf he. try subst args0. rw hunf in e. noconf e.
    rw -ha in e0.
    replace (nth_error (map aa_arg (pre ++ a :: suffix)) narg)
      with (Some a.(aa_arg)) in e0.
    2:{ rw map_app nth_error_app_ge; [len; lia|].
        replace (narg - #|map aa_arg pre|) with 0 by (len; lia).
        reflexivity. }
    discriminate e0.
  - apply mkApps_notApp_inj in H as [he ha];
      [|reflexivity|reflexivity].
    noconf he. try subst args0. rw hunf in e. noconf e.
    rw -ha in e0.
    replace (nth_error (map aa_arg (pre ++ a :: suffix)) narg)
      with (Some a.(aa_arg)) in e0.
    2:{ rw map_app nth_error_app_ge; [len; lia|].
        replace (narg - #|map aa_arg pre|) with 0 by (len; lia).
        reflexivity. }
    noconf e0. exact (hstep (dn_whnf_ne Σ Γ _ hw)).
  - apply mkApps_notApp_inj in H as [he ha];
      [|reflexivity|reflexivity].
    noconf he. try subst args0. rw hunf in e. noconf e.
    rw -ha in e0.
    replace (nth_error (pre ++ a :: suffix) narg) with (Some a) in e0.
    2:{ rw nth_error_app_ge; [lia|]. rw hpre Nat.sub_diag.
        reflexivity. }
    noconf e0. exact (term_relevance_unique harg t hrel i).
Qed.

Definition whne_step_property (j : normalization_judgment) : Type :=
  match j with
  | nj_whne Γ t => forall u, whred1 Σ Γ t u -> False
  | _ => unit
  end.

Lemma normal_derivation_whne_no_step
    (hguard : IrrelevantCaseGuardConsistent) j
    (h : certified_derivation Σ j) : whne_step_property j.
Proof.
  induction h; cbn [whne_step_property] in *; try exact tt.
  all: intros w hu.
  (* the three fixpoint neutrals are settled BEFORE the inversion, because
     the application congruence hides the fixpoint rule one spine down and
     carries none of its premises *)
  9:{ exfalso.
      destruct (normal_derivation_step_fix _ hu _ _ _ _ _ eq_refl e) as [hlt _].
      rw nth_error_None in e0. len in e0. lia. }
  9:{ exfalso.
      destruct (normal_derivation_step_fix_cases _ hu _ _ _ _ _ eq_refl e)
        as [a0 [hnth [_ hcase]]].
      rw nth_error_map hnth in e0. cbn in e0. noconf e0.
      destruct hcase as [hc|[a' hstep]]; [|exact (IHh _ hstep)].
      unfold is_constructor in hc. rw nth_error_map hnth in hc. cbn in hc.
      pose proof (whne_not_value_former _ _ h) as hv.
      pose proof (isConstruct_app_value_former _ hc) as hvt. congruence. }
  9:{ exfalso.
      destruct (normal_derivation_step_fix_cases _ hu _ _ _ _ _ eq_refl e)
        as [a0 [hnth [[Targ' [hT' hrel]] _]]].
      rw e0 in hnth. noconf hnth.
      exact (term_relevance_unique hT' t hrel i). }
  all: depelim hu.
  all: try (exfalso; match goal with
    | W : certified_derivation Σ (nj_whne _ _) |- _ =>
        pose proof (whne_not_value_former _ _ W) as hw; discriminate hw
    end).
  all: try relevance_clash.
  all: try (now eapply whne_not_mkApps_cofix; eassumption).
  all: try congruence.
  all: try (now eapply IHh; eassumption).
  all: try head_absurd.
  all: try (exfalso; apply (f_equal head) in H;
    rw (head_tapp (mk_app_annot na sA sB A B a) f) head_mkApps in H;
    unfold isFixApp in e; rw H in e; discriminate e).
  all: try (exact (relevance_absurd d0 d e2 e)).
  all: try (match goal with
    | D : irrelevant_case_data _ _ _ _ _ ?brs, E : ?brs = [] |- _ =>
        pose proof (ic_one_branch D) as eb; congruence
    end).
  all: try (exfalso; apply (f_equal head) in H; rw head_mkApps in H; cbn in H;
    noconf H; congruence).
  - (* two lookups of one constant *)
    pose proof d as dg. pose proof d0 as dg0.
    unshelve eapply declared_constant_to_gen in dg, dg0; tea.
    rw (declared_constant_inj _ _ dg dg0) in e. congruence.
  - (* the irrelevant case is stuck because the two sides of its branch
       comparison differ, and contracts because they agree *)
    pose proof (hguard _ _ _ _ _ d0 d _ _ _ _
      hu1 hu2 h1 h2) as hg.
    congruence.
Qed.

(** So the weak-head reduction of the previous section is deterministic as
    soon as uniqueness of type normal forms is available. *)
Corollary whne_no_step_of_guard
    (hguard : IrrelevantCaseGuardConsistent) : whne_no_step.
Proof.
  intros Γ t u h hs.
  exact (normal_derivation_whne_no_step hguard _ h u hs).
Qed.

Lemma red_from_whnf_of_guard
    (hguard : IrrelevantCaseGuardConsistent) Γ t u :
  whnf Σ Γ t -> whred Σ Γ t u -> u = t.
Proof.
  intros hw hr. depelim hr; [reflexivity|].
  exfalso.
  exact (whnf_no_step_of_whne (whne_no_step_of_guard hguard)
    _ _ _ hw hr1).
Qed.

Corollary whne_no_step_of_unique (huniq : TypeNormalUnique) : whne_no_step.
Proof.
  exact (whne_no_step_of_guard (irrelevant_case_guard_unique huniq)).
Qed.

Corollary red_whnf_unique_of_unique (huniq : TypeNormalUnique) Γ t u v :
  whred Σ Γ t u -> whnf Σ Γ u ->
  whred Σ Γ t v -> whnf Σ Γ v ->
  u = v.
Proof.
  exact (red_whnf_unique (whnf_no_step_of_whne (whne_no_step_of_unique huniq))
    Γ t u v).
Qed.

(** The representatives chosen by the two reduction judgments are fixed by
    their source.  These are the facts used when comparing the recursive
    normalizations after two derivations have exposed their heads. *)
Lemma red_type_representative_unique (huniq : TypeNormalUnique)
    Γ A X Y s s' :
  deep_red_type Σ Γ A X s ->
  deep_red_type Σ Γ A Y s' -> X = Y.
Proof.
  intros h h'. depelim h. depelim h'.
  eapply red_whnf_unique_of_unique; eassumption.
Qed.

Lemma red_term_representative_unique (huniq : TypeNormalUnique)
    Γ t X Y A B s s' :
  deep_red_term Σ Γ t X A s ->
  deep_red_term Σ Γ t Y B s' -> X = Y.
Proof.
  intros h h'. depelim h. depelim h'.
  eapply red_whnf_unique_of_unique; eassumption.
Qed.

(** A term has at most one deep normal form, up to the comparison.  Needed
    at [cumul_Refl], where the two derivations normalize the same term, and
    at every congruence, where a component's two normalizations are not the
    ones the induction picked.  The choices a normalization makes are the
    reduction it begins with, which [weak_head_step_unique] pins down, and
    the sort and type form it is read at, which unicity of typing pins
    down. *)
Definition DeepNormalUnique : Type :=
  forall Γ t A n m nA mA s s',
    deep_normal Σ Γ t n A nA s ->
    deep_normal Σ Γ t m A mA s' ->
    normal_form_eqb Σ n m = true.

Lemma type_whnf_sort_unique Γ s n m S S' :
  deep_type_whnf Σ Γ (tSort s) n S ->
  deep_type_whnf Σ Γ (tSort s) m S' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'. depelim h; depelim h'; try apply normal_form_eqb_refl.
  all: try (match goal with
       | H : certified_derivation Σ (nj_whne _ (tSort _)) |- _ =>
           pose proof (whne_not_value_former _ _ H) as hv;
           discriminate hv
       end).
Qed.

Lemma type_sort_unique Γ s n m S S' :
  deep_type Σ Γ (tSort s) n S ->
  deep_type Σ Γ (tSort s) m S' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'. depelim h. depelim h'.
  depelim h1. depelim h'1.
  pose proof (red_from_sort h1_1) as ->.
  pose proof (red_from_sort h'1_1) as ->.
  exact (type_whnf_sort_unique _ _ _ _ _ _ h2 h'2).
Qed.

Lemma type_whnf_product_unique (huniq : TypeNormalUnique)
    Γ na sA sB A B n m S S' :
  deep_type_whnf Σ Γ (tProd na sA sB A B) n S ->
  deep_type_whnf Σ Γ (tProd na sA sB A B) m S' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'. depelim h; depelim h'.
  all: try (match goal with
       | H : certified_derivation Σ (nj_whne _ (tProd _ _ _ _ _)) |- _ =>
           pose proof (whne_not_value_former _ _ H) as hv;
           discriminate hv
       end).
  cbn [normal_form_eqb]. rw eqb_refl !normal_sort_eqb_refl.
  rw (huniq _ _ _ _ _ _ h1 h'1) (huniq _ _ _ _ _ _ h2 h'2).
  reflexivity.
Qed.

Lemma type_product_unique (huniq : TypeNormalUnique)
    Γ na sA sB A B n m S S' :
  deep_type Σ Γ (tProd na sA sB A B) n S ->
  deep_type Σ Γ (tProd na sA sB A B) m S' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'. depelim h. depelim h'. depelim h1. depelim h'1.
  pose proof (red_from_value_former Γ (tProd na sA sB A B) A'
    eq_refl h1_1) as ->.
  pose proof (red_from_value_former Γ (tProd na sA sB A B) A'0
    eq_refl h'1_1) as ->.
  exact (type_whnf_product_unique huniq _ _ _ _ _ _ _ _ _ _
    h2 h'2).
Qed.

Definition ArgsNormalUnique : Type :=
  forall Γ args Δ n m,
    deep_args Σ Γ args Δ n ->
    deep_args Σ Γ args Δ m ->
    normal_form_eqb Σ n m = true.

Definition args_unique_property (j : normalization_judgment) : Type :=
  match j with
  | nj_args Γ args Δ n =>
      forall m, deep_args Σ Γ args Δ m ->
        normal_form_eqb Σ n m = true
  | _ => unit
  end.

Lemma normal_derivation_args_unique (hterm : DeepNormalUnique) j
    (h : certified_derivation Σ j) : args_unique_property j.
Proof.
  induction h; cbn [args_unique_property] in *; try exact tt.
  - intros m hm. depelim hm. apply normal_form_eqb_refl.
  - intros m hm. depelim hm. cbn [normal_form_eqb].
    rw (hterm _ _ _ _ _ _ _ _ _ h2 hm2) (IHh3 _ hm3).
    reflexivity.
  - intros m hm. depelim hm. exact (IHh _ hm).
Qed.

Lemma args_unique_of_term_unique (hterm : DeepNormalUnique) : ArgsNormalUnique.
Proof.
  intros Γ args Δ n m h hm.
  exact (normal_derivation_args_unique hterm _ h m hm).
Qed.

Definition ContextNormalUnique : Type :=
  forall Γ Δ n m,
    deep_context Σ Γ Δ n ->
    deep_context Σ Γ Δ m ->
    normal_form_eqb Σ n m = true.

Definition context_unique_property (j : normalization_judgment) : Type :=
  match j with
  | nj_context Γ Δ n =>
      forall m, deep_context Σ Γ Δ m ->
        normal_form_eqb Σ n m = true
  | _ => unit
  end.

Lemma normal_derivation_context_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique) j
    (h : certified_derivation Σ j) : context_unique_property j.
Proof.
  induction h; cbn [context_unique_property] in *; try exact tt.
  - intros m hm. depelim hm. apply normal_form_eqb_refl.
  - intros m hm. depelim hm. cbn [normal_form_eqb].
    rw !eqb_refl !normal_sort_eqb_refl.
    rw (htype _ _ _ _ _ _ h2 hm2) (IHh1 _ hm1). reflexivity.
  - intros m hm. depelim hm. cbn [normal_form_eqb].
    rw eqb_refl normal_sort_eqb_refl.
    rw (htype _ _ _ _ _ _ h2 hm2)
       (hterm _ _ _ _ _ _ _ _ _ h3 hm3) (IHh1 _ hm1).
    reflexivity.
Qed.

Lemma context_unique_of_type_term_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique) :
    ContextNormalUnique.
Proof.
  intros Γ Δ n m h hm.
  exact (normal_derivation_context_unique htype hterm _ h m hm).
Qed.

Definition BranchesNormalUnique : Type :=
  forall Γ ci md id p k ctors brs n m,
    deep_branches Σ Γ ci md id p k ctors brs n ->
    deep_branches Σ Γ ci md id p k ctors brs m ->
    normal_form_eqb Σ n m = true.

Definition branches_unique_property (j : normalization_judgment) : Type :=
  match j with
  | nj_branches Γ ci md id p k ctors brs n =>
      forall m, deep_branches Σ Γ ci md id p k ctors brs m ->
        normal_form_eqb Σ n m = true
  | _ => unit
  end.

Lemma normal_derivation_branches_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique)
    (hctx : ContextNormalUnique) j (h : certified_derivation Σ j) :
    branches_unique_property j.
Proof.
  induction h; cbn [branches_unique_property] in *; try exact tt.
  - intros m hm. depelim hm. apply normal_form_eqb_refl.
  - intros m hm. depelim hm. cbn [normal_form_eqb].
    rw (hctx _ _ _ _ h1 hm1)
       (htype _ _ _ _ _ _ h2 hm2)
       (hterm _ _ _ _ _ _ _ _ _ h3 hm3) (IHh4 _ hm4).
    reflexivity.
Qed.

Lemma branches_unique_of_type_term_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique) :
    BranchesNormalUnique.
Proof.
  intros Γ ci md id p k ctors brs n m h hm.
  exact (normal_derivation_branches_unique htype hterm
    (context_unique_of_type_term_unique htype hterm) _ h m hm).
Qed.

Definition MfixNormalUnique : Type :=
  forall Γ Ξ defs n m,
    deep_mfix Σ Γ Ξ defs n ->
    deep_mfix Σ Γ Ξ defs m ->
    normal_form_eqb Σ n m = true.

Definition mfix_unique_property (j : normalization_judgment) : Type :=
  match j with
  | nj_mfix Γ Ξ defs n =>
      forall m, deep_mfix Σ Γ Ξ defs m ->
        normal_form_eqb Σ n m = true
  | _ => unit
  end.

Lemma normal_derivation_mfix_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique) j
    (h : certified_derivation Σ j) : mfix_unique_property j.
Proof.
  induction h; cbn [mfix_unique_property] in *; try exact tt.
  - intros m hm. depelim hm. apply normal_form_eqb_refl.
  - intros m hm. depelim hm. cbn [normal_form_eqb].
    rw !eqb_refl !normal_sort_eqb_refl.
    rw (htype _ _ _ _ _ _ h1 hm1)
       (hterm _ _ _ _ _ _ _ _ _ h2 hm2) (IHh3 _ hm3).
    reflexivity.
Qed.

Lemma mfix_unique_of_type_term_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique) : MfixNormalUnique.
Proof.
  intros Γ Ξ defs n m h hm.
  exact (normal_derivation_mfix_unique htype hterm _ h m hm).
Qed.

Lemma type_whnf_ind_unique (hargs : ArgsNormalUnique)
    Γ i u args n m S S' :
  deep_type_whnf Σ Γ (tInd i u args) n S ->
  deep_type_whnf Σ Γ (tInd i u args) m S' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'. depelim h; depelim h'.
  all: try (match goal with
       | H : certified_derivation Σ (nj_whne _ (tInd _ _ _)) |- _ =>
           pose proof (whne_not_value_former _ _ H) as hv;
           discriminate hv
       end).
  pose proof d as dg. pose proof d0 as dg0.
  unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
  destruct (declared_inductive_inj dg dg0) as [<- <-].
  cbn [normal_form_eqb]. rw eqb_refl (normal_form_eqb_refl _ (normal_instance u)).
  exact (hargs _ _ _ _ _ h h').
Qed.

Lemma type_ind_unique (hargs : ArgsNormalUnique)
    Γ i u args n m S S' :
  deep_type Σ Γ (tInd i u args) n S ->
  deep_type Σ Γ (tInd i u args) m S' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'. depelim h. depelim h'. depelim h1. depelim h'1.
  pose proof (red_from_value_former Γ (tInd i u args) A'
    eq_refl h1_1) as ->.
  pose proof (red_from_value_former Γ (tInd i u args) A'0
    eq_refl h'1_1) as ->.
  exact (type_whnf_ind_unique hargs _ _ _ _ _ _ _ _ h2 h'2).
Qed.

Definition NeutralNormalUnique : Type :=
  forall Γ t A B n m s s',
    deep_neutral Σ Γ t n A s ->
    deep_neutral Σ Γ t m B s' ->
    normal_form_eqb Σ n m = true.

Lemma type_whnf_neutral_unique (hneutral : NeutralNormalUnique)
    Γ A n m s s' :
  whne Σ Γ A ->
  deep_type_whnf Σ Γ A n s ->
  deep_type_whnf Σ Γ A m s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros hw h h'. depelim h; depelim h'.
  all: try (pose proof (whne_not_value_former _ _ hw) as hv;
    discriminate hv).
  exact (hneutral _ _ _ _ _ _ _ _ h2 h'2).
Qed.

Lemma type_neutral_unique
    (hguard : IrrelevantCaseGuardConsistent)
    (hneutral : NeutralNormalUnique) Γ A n m s s' :
  whne Σ Γ A ->
  deep_type Σ Γ A n s ->
  deep_type Σ Γ A m s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros hw h h'. depelim h. depelim h'. depelim h1. depelim h'1.
  pose proof (red_from_whnf_of_guard hguard Γ A A'
    (dn_whnf_ne Σ Γ A hw) h1_1) as ->.
  pose proof (red_from_whnf_of_guard hguard Γ A A'0
    (dn_whnf_ne Σ Γ A hw) h'1_1) as ->.
  exact (type_whnf_neutral_unique hneutral _ _ _ _ _ _ hw h2 h'2).
Qed.

(** The two atomic neutrals carry no recursively normalized components.
    Reducing their inferred types does not change the comparison form. *)
Definition neutral_rel_form_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral _ (tRel i) n _ _ => n = nfRel i
  | _ => unit
  end.

Lemma normal_derivation_neutral_rel_form j (h : certified_derivation Σ j) :
    neutral_rel_form_property j.
Proof.
  induction h; cbn [neutral_rel_form_property] in *; try exact tt;
    try (destruct (mkApps (tFix mfix idx) args) eqn:em;
      cbn; try exact tt; exfalso;
      apply (f_equal head) in em; rw head_mkApps in em;
      cbn in em; discriminate em).
  - reflexivity.
  - exact IHh1.
Qed.

Definition neutral_const_form_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral _ (tConst c u) n _ _ => n = nfConst c (normal_instance u)
  | _ => unit
  end.

Lemma normal_derivation_neutral_const_form j (h : certified_derivation Σ j) :
    neutral_const_form_property j.
Proof.
  induction h; cbn [neutral_const_form_property] in *; try exact tt;
    try (destruct (mkApps (tFix mfix idx) args) eqn:em;
      cbn; try exact tt; exfalso;
      apply (f_equal head) in em; rw head_mkApps in em;
      cbn in em; discriminate em).
  - reflexivity.
  - exact IHh1.
Qed.

Lemma neutral_rel_unique Γ i A B n m s s' :
  deep_neutral Σ Γ (tRel i) n A s ->
  deep_neutral Σ Γ (tRel i) m B s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'.
  rw (normal_derivation_neutral_rel_form _ h)
    (normal_derivation_neutral_rel_form _ h').
  apply normal_form_eqb_refl.
Qed.

Lemma neutral_const_unique Γ c u A B n m s s' :
  deep_neutral Σ Γ (tConst c u) n A s ->
  deep_neutral Σ Γ (tConst c u) m B s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'.
  rw (normal_derivation_neutral_const_form _ h)
    (normal_derivation_neutral_const_form _ h').
  apply normal_form_eqb_refl.
Qed.

Lemma neutral_app_components_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique)
    Γ na sA sB A B a nf nf' nA nA' nB nB' narg narg' :
  normal_form_eqb Σ nf nf' = true ->
  deep_type Σ Γ A nA sA -> deep_type Σ Γ A nA' sA ->
  deep_type Σ (Γ ,, vass na sA A) B nB sB ->
  deep_type Σ (Γ ,, vass na sA A) B nB' sB ->
  deep_normal Σ Γ a narg A nA sA ->
  deep_normal Σ Γ a narg' A nA' sA ->
  normal_form_eqb Σ
    (nfApp na.(binder_relevance) sA sB nf nA nB narg)
    (nfApp na.(binder_relevance) sA sB nf' nA' nB' narg') = true.
Proof.
  intros efn hA hA' hB hB' ha ha'.
  cbn [normal_form_eqb]. rw !eqb_refl !normal_sort_eqb_refl.
  rw efn
     (htype _ _ _ _ _ _ hA hA')
     (htype _ _ _ _ _ _ hB hB')
     (hterm _ _ _ _ _ _ _ _ _ ha ha').
  reflexivity.
Qed.

Lemma neutral_proj_components_unique
    (hterm : DeepNormalUnique)
    Γ p u params s md nparams nparams' nc nc' :
  deep_args Σ Γ params
    (List.rev (subst_instance u (ind_params md : context))) nparams ->
  deep_args Σ Γ params
    (List.rev (subst_instance u (ind_params md : context))) nparams' ->
  normal_form_eqb Σ nc nc' = true ->
  normal_form_eqb Σ
    (nfProj p (normal_instance u) nparams s nc)
    (nfProj p (normal_instance u) nparams' s nc') = true.
Proof.
  intros hparams hparams' ec.
  cbn [normal_form_eqb]. rw eqb_refl normal_sort_eqb_refl.
  rw (normal_form_eqb_refl _ (normal_instance u))
     (args_unique_of_term_unique hterm _ _ _ _ _ hparams hparams') ec.
  reflexivity.
Qed.

(** When the head of an application is not a fixpoint, its neutral form has
    the application constructor.  The reduction-of-type rule leaves that
    form untouched. *)
Definition neutral_app_form_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral _ (tApp na sa sb A B f a) n _ _ =>
      isFixApp f = false ->
      ∑ nf nA nB narg,
        n = nfApp na.(binder_relevance) sa sb nf nA nB narg
  | _ => unit
  end.

Lemma normal_derivation_neutral_app_form j (h : certified_derivation Σ j) :
    neutral_app_form_property j.
Proof.
  induction h; cbn [neutral_app_form_property] in *; try exact tt.
  - intros _. exists nf, nA, nB, narg. reflexivity.
  - destruct (mkApps (tFix mfix idx) args) eqn:em;
      cbn [neutral_app_form_property]; try exact tt.
    intro hf. exfalso.
    unfold isFixApp in hf.
    apply (f_equal head) in em. rw head_mkApps in em. cbn in em.
    rw (head_tapp (mk_app_annot na sA sB t1_1 t1_2 t1_4) t1_3) in em.
    rw -em in hf. discriminate hf.
  - exact IHh1.
Qed.

Lemma neutral_app_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique)
    Γ na sa sb A B f a n m X Y sx sy :
  isFixApp f = false ->
  (* The head is neutral at the type ITS OWN head declares, which the two
     derivations need not agree on, so the hypothesis quantifies both. *)
  (forall nf nf' Tf Tf' S S',
    deep_neutral Σ Γ f nf Tf S ->
    deep_neutral Σ Γ f nf' Tf' S' ->
    normal_form_eqb Σ nf nf' = true) ->
  deep_neutral Σ Γ (tApp na sa sb A B f a) n X sx ->
  deep_neutral Σ Γ (tApp na sa sb A B f a) m Y sy ->
  normal_form_eqb Σ n m = true.
Proof.
  intros hf hfun h h'.
  destruct (normal_derivation_neutral_app_form _ h hf)
    as (nf & nA & nB & narg & ->).
  destruct (normal_derivation_neutral_app_form _ h' hf)
    as (nf' & nA' & nB' & narg' & ->).
  destruct (normal_derivation_neutral_app_inv h)
    as (na0 & A0 & B0 & f0 & a0 & S & Tf & he & hr & hl & hft & hfn & hA & hB & ha).
  destruct (normal_derivation_neutral_app_inv h')
    as (na1 & A1 & B1 & f1 & a1 & S' & Tf' & he' & hr' & hl' & hft' & hfn' & hA' & hB' & ha').
  noconf he. noconf he'.
  eapply (neutral_app_components_unique htype hterm);
    [exact (hfun _ _ _ _ _ _ hfn hfn')|eassumption..].
Qed.

Definition neutral_proj_form_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral _ (tProj p u params s c) n _ _ =>
      ∑ nparams nc,
        n = nfProj p (normal_instance u) nparams s nc
  | _ => unit
  end.

Lemma normal_derivation_neutral_proj_form j (h : certified_derivation Σ j) :
    neutral_proj_form_property j.
Proof.
  induction h; cbn [neutral_proj_form_property] in *; try exact tt;
    try (destruct (mkApps (tFix mfix idx) args) eqn:em;
      cbn; try exact tt; exfalso;
      apply (f_equal head) in em; rw head_mkApps in em;
      cbn in em; discriminate em).
  - exists nparams, nc. reflexivity.
  - exact IHh1.
Qed.

Lemma neutral_proj_unique
    (hterm : DeepNormalUnique)
    Γ p u params s c n m X Y sx sy :
  (* As at the application: the scrutinee is neutral at its own type. *)
  (forall nc nc' Tc Tc' sr sr',
    deep_neutral Σ Γ c nc Tc sr ->
    deep_neutral Σ Γ c nc' Tc' sr' ->
    normal_form_eqb Σ nc nc' = true) ->
  deep_neutral Σ Γ (tProj p u params s c) n X sx ->
  deep_neutral Σ Γ (tProj p u params s c) m Y sy ->
  normal_form_eqb Σ n m = true.
Proof.
  intros hscrut h h'.
  destruct (normal_derivation_neutral_proj_form _ h)
    as (nparams & nc & ->).
  destruct (normal_derivation_neutral_proj_form _ h')
    as (nparams' & nc' & ->).
  destruct (normal_derivation_neutral_proj_inv h)
    as (u0 & params0 & c0 & md & id & cd & pd & sr & nI & nfield & Tc & src &
        he & ei & hd & hlen & hI & hparams & hct & hc & hfield & hs).
  destruct (normal_derivation_neutral_proj_inv h')
    as (u1 & params1 & c1 & md' & id' & cd' & pd' & sr' & nI' & nfield' & Tc' & src' &
        he' & ei' & hd' & hlen' & hI' & hparams' & hct' & hc' & hfield' & hs').
  noconf he. noconf he'.
  pose proof hd as hdg. pose proof hd' as hdg'.
  unshelve eapply declared_projection_to_gen in hdg, hdg'; tea.
  destruct (declared_projection_inj hdg hdg') as [<- [<- [<- <-]]].
  eapply (neutral_proj_components_unique hterm);
    [eassumption|eassumption|
      exact (hscrut _ _ _ _ _ _ hc hc')].
Qed.

Definition type_unique_property (j : normalization_judgment) : Type :=
  match j with
  | nj_type Γ A n s =>
      forall m s', deep_type Σ Γ A m s' ->
        normal_form_eqb Σ n m = true
  | nj_type_whnf Γ A n s =>
      forall m s', deep_type_whnf Σ Γ A m s' ->
        normal_form_eqb Σ n m = true
  | _ => unit
  end.

Lemma normal_derivation_type_unique
    (hnf : whnf_no_step) (hterm : DeepNormalUnique)
    (hneutral : NeutralNormalUnique) j
    (h : certified_derivation Σ j) : type_unique_property j.
Proof.
  induction h; cbn [type_unique_property] in *; try exact tt.
  - intros m s' hm. depelim hm.
    pose proof (red_type_representative_unique_of_no_step hnf
      _ _ _ _ _ _ h1 hm1) as ->.
    exact (IHh2 _ _ hm2).
  - intros m s' hm. exact (type_whnf_sort_unique _ _ _ _ _ _
      (dn_type_sort Σ Γ s S t e) hm).
  - intros m s' hm. depelim hm.
    + cbn [normal_form_eqb]. rw eqb_refl !normal_sort_eqb_refl.
      rw (IHh1 _ _ hm1) (IHh2 _ _ hm2). reflexivity.
    + exfalso. pose proof (whne_not_value_former _ _ hm1) as hv.
      discriminate hv.
  - intros m s' hm. exact (type_whnf_ind_unique
      (args_unique_of_term_unique hterm) _ _ _ _ _ _ _ _
      (dn_type_ind Σ Γ i u args mdecl idecl S nargs d t e h) hm).
  - intros m s0 hm. depelim hm.
    + exfalso. match goal with
      | H : certified_derivation Σ (nj_whne _ _) |- _ =>
          pose proof (whne_not_value_former _ _ H) as hv
      end. discriminate hv.
    + exfalso. match goal with
      | H : certified_derivation Σ (nj_whne _ _) |- _ =>
          pose proof (whne_not_value_former _ _ H) as hv
      end. discriminate hv.
    + exfalso. match goal with
      | H : certified_derivation Σ (nj_whne _ _) |- _ =>
          pose proof (whne_not_value_former _ _ H) as hv
      end. discriminate hv.
    + exact (hneutral _ _ _ _ _ _ _ _ h2 hm2).
Qed.

Lemma type_unique_of_no_step_term_neutral
    (hnf : whnf_no_step) (hterm : DeepNormalUnique)
    (hneutral : NeutralNormalUnique) : TypeNormalUnique.
Proof.
  intros Γ A nA mA s s' h hm.
  exact (normal_derivation_type_unique hnf hterm hneutral _ h mA s' hm).
Qed.

Lemma type_unique_of_guard_term_neutral
    (hguard : IrrelevantCaseGuardConsistent)
    (hterm : DeepNormalUnique) (hneutral : NeutralNormalUnique) :
    TypeNormalUnique.
Proof.
  exact (type_unique_of_no_step_term_neutral
    (whnf_no_step_of_whne (whne_no_step_of_guard hguard))
    hterm hneutral).
Qed.

Definition spine_nil_form_property (j : normalization_judgment) : Type :=
  match j with
  | nj_spine _ _ _ [] n _ => n = nfNil
  | _ => unit
  end.

Lemma normal_derivation_spine_nil_form j (h : certified_derivation Σ j) :
    spine_nil_form_property j.
Proof.
  induction h; cbn [spine_nil_form_property] in *; try exact tt.
  - reflexivity.
Qed.

Definition SpineNormalUnique : Type :=
  forall Γ h T T' args n m X Y,
    deep_spine Σ Γ h T args n X ->
    deep_spine Σ Γ h T' args m Y ->
    normal_form_eqb Σ n m = true.

Definition spine_unique_property (j : normalization_judgment) : Type :=
  match j with
  | nj_spine Γ h _ args n X =>
      forall T' m Y, deep_spine Σ Γ h T' args m Y ->
        normal_form_eqb Σ n m = true
  | _ => unit
  end.

Lemma normal_derivation_spine_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique) j
    (h : certified_derivation Σ j) : spine_unique_property j.
Proof.
  induction h; cbn [spine_unique_property] in *; try exact tt.
  - intros U m Y hm. pose proof (normal_derivation_spine_nil_form _ hm) as ->.
    apply normal_form_eqb_refl.
  - (* The two walks consume the SAME annotation, since they consume the same
       list, and nothing re-indexes a spine's incoming type, so the other walk
       takes the same rule at this step. *)
    intros U m Y hm. depelim hm.
    cbn [normal_form_eqb]. rw !eqb_refl !normal_sort_eqb_refl.
    rw (htype _ _ _ _ _ _ h2 hm1) (htype _ _ _ _ _ _ h3 hm2)
       (hterm _ _ _ _ _ _ _ _ _ h4 hm3) (IHh4 _ _ _ hm4).
    reflexivity.
Qed.

Lemma spine_unique_of_type_term_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique) : SpineNormalUnique.
Proof.
  intros Γ h0 T T' args n m X Y h hm.
  exact (normal_derivation_spine_unique htype hterm _ h T' m Y hm).
Qed.

Lemma neutral_fix_components_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique)
    Γ mfix idx (decl : def sort term) args A B nds nds' nargs nargs' :
  deep_mfix Σ Γ (fix_context mfix) mfix nds ->
  deep_mfix Σ Γ (fix_context mfix) mfix nds' ->
  deep_spine Σ Γ (tFix mfix idx) decl.(dtype) args nargs A ->
  deep_spine Σ Γ (tFix mfix idx) decl.(dtype) args nargs' B ->
  normal_form_eqb Σ (nfFix idx nds nargs) (nfFix idx nds' nargs') = true.
Proof.
  intros hdefs hdefs' hargs hargs'.
  cbn [normal_form_eqb]. rw eqb_refl.
  rw (mfix_unique_of_type_term_unique htype hterm _ _ _ _ _ hdefs hdefs')
     (spine_unique_of_type_term_unique htype hterm
       _ _ _ _ _ _ _ _ _ hargs hargs').
  reflexivity.
Qed.

Definition neutral_fix_form_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral _ t n _ _ =>
      forall mfix idx args, t = mkApps (tFix mfix idx) args ->
        ∑ nds nargs, n = nfFix idx nds nargs
  | _ => unit
  end.

Lemma normal_derivation_neutral_fix_form j (h : certified_derivation Σ j) :
    neutral_fix_form_property j.
Proof.
  induction h; cbn [neutral_fix_form_property] in *; try exact tt.
  all: intros mfix' idx' args' he.
  all: try head_absurd.
  - apply (f_equal head) in he.
    rw (head_tapp (mk_app_annot na sA sB A B a) f) head_mkApps in he.
    unfold isFixApp in e. rw he in e. discriminate e.
  - apply mkApps_notApp_inj in he as [eh _]; [|reflexivity|reflexivity].
    noconf eh. exists nds, nargs. reflexivity.
  - exact (IHh1 _ _ _ he).
Qed.

Lemma neutral_fix_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique)
    Γ mfix idx args n m A B s s' :
  deep_neutral Σ Γ (mkApps (tFix mfix idx) args) n A s ->
  deep_neutral Σ Γ (mkApps (tFix mfix idx) args) m B s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'.
  destruct (normal_derivation_neutral_fix_form _ h _ _ _ eq_refl)
    as (nds & nargs & ->).
  destruct (normal_derivation_neutral_fix_form _ h' _ _ _ eq_refl)
    as (nds' & nargs' & ->).
  destruct (normal_derivation_neutral_fix_inv h)
    as (mf & decl & ar & T & he & hdecl & ht & hg & hty & hbody & hw & hdefs & hargs).
  destruct (normal_derivation_neutral_fix_inv h')
    as (mf' & decl' & ar' & T' & he' & hdecl' & ht' & hg' & hty' & hbody' & hw' & hdefs' & hargs').
  apply mkApps_notApp_inj in he as [eh ea]; [|reflexivity|reflexivity].
  apply mkApps_notApp_inj in he' as [eh' ea']; [|reflexivity|reflexivity].
  noconf eh. noconf eh'. subst ar ar'.
  rw hdecl in hdecl'. noconf hdecl'.
  eapply neutral_fix_components_unique; eassumption.
Qed.

Definition neutral_case_form_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral _ (tCase ci p c brs) n _ _ =>
      ∑ nparams nctx nret nbs nc tests,
        n = nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
          (normal_instance p.(puinst)) nparams nctx nret nbs nc tests
  | _ => unit
  end.

Lemma normal_derivation_neutral_case_form j (h : certified_derivation Σ j) :
    neutral_case_form_property j.
Proof.
  induction h; cbn [neutral_case_form_property] in *; try exact tt;
    try (destruct (mkApps (tFix mfix idx) args) eqn:em;
      cbn; try exact tt; exfalso;
      apply (f_equal head) in em; rw head_mkApps in em;
      cbn in em; discriminate em).
  - exists nparams, nctx, nret, nbs, nc, nfNil. reflexivity.
  - exists nparams, nctx, nret, nbs, nc, (nfCons nl (nfCons nr nfNil)).
    reflexivity.
  - exists nparams, nctx, nret, nfNil, nc, nfNil. reflexivity.
  - exact IHh1.
Qed.

Definition neutral_case_relevant_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral _ (tCase ci p c brs) n _ _ =>
      forall md id, declared_inductive Σ ci.(ci_ind) md id ->
        id.(ind_relevance) = Relevant ->
        ∑ nparams nctx nret nbs nc,
          n = nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
            (normal_instance p.(puinst)) nparams nctx nret nbs nc nfNil
  | _ => unit
  end.

Lemma normal_derivation_neutral_case_relevant j
    (h : certified_derivation Σ j) : neutral_case_relevant_property j.
Proof.
  induction h; cbn [neutral_case_relevant_property] in *; try exact tt;
    try (destruct (mkApps (tFix mfix idx) args) eqn:em;
      cbn; try exact tt; exfalso;
      apply (f_equal head) in em; rw head_mkApps in em;
      cbn in em; discriminate em).
  - intros md id hd hr.
    exists nparams, nctx, nret, nbs, nc. reflexivity.
  - intros md id hd hr. exfalso.
    exact (relevance_absurd hd (ic_declared d) hr (ic_relevance d)).
  - intros md id hd hr. exfalso.
    exact (relevance_absurd hd d hr e0).
  - exact IHh1.
Qed.

Lemma neutral_case_relevant_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique)
    Γ ci p c brs n m A B s s' md id :
  declared_inductive Σ ci.(ci_ind) md id ->
  id.(ind_relevance) = Relevant ->
  (forall nc nc' Tc Tc' si si',
    deep_neutral Σ Γ c nc Tc si ->
    deep_neutral Σ Γ c nc' Tc' si' ->
    normal_form_eqb Σ nc nc' = true) ->
  deep_neutral Σ Γ (tCase ci p c brs) n A s ->
  deep_neutral Σ Γ (tCase ci p c brs) m B s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros hd hr hscrut h h'.
  destruct (normal_derivation_neutral_case_relevant _ h _ _ hd hr)
    as (nparams & nctx & nret & nbs & nc & ->).
  destruct (normal_derivation_neutral_case_relevant _ h' _ _ hd hr)
    as (nparams' & nctx' & nret' & nbs' & nc' & ->).
  destruct (normal_derivation_neutral_case_inv wfΣ hd hr h)
    as (ci0 & p0 & c0 & brs0 & md0 & id0 & si0 & sI0 & nI0 & Tc0 & nTc0 &
        he0 & _ & _ & _ & _ & _ & hd0 & _ & _ & _ & _ &
        hargs0 & hctx0 & hret0 & hbr0 & hc0 & _ & _ & _).
  destruct (normal_derivation_neutral_case_inv wfΣ hd hr h')
    as (ci1 & p1 & c1 & brs1 & md1 & id1 & si1 & sI1 & nI1 & Tc1 & nTc1 &
        he1 & _ & _ & _ & _ & _ & hd1 & _ & _ & _ & _ &
        hargs1 & hctx1 & hret1 & hbr1 & hc1 & _ & _ & _).
  noconf he0. noconf he1.
  pose proof hd0 as hdg0. pose proof hd1 as hdg1.
  unshelve eapply declared_inductive_to_gen in hdg0, hdg1; tea.
  destruct (declared_inductive_inj hdg0 hdg1) as [<- <-].
  cbn [normal_form_eqb]. rw !eqb_refl !normal_sort_eqb_refl.
  rw (normal_form_eqb_refl _ (normal_instance p.(puinst)))
     (args_unique_of_term_unique hterm _ _ _ _ _ hargs0 hargs1)
     (context_unique_of_type_term_unique htype hterm _ _ _ _ hctx0 hctx1)
     (htype _ _ _ _ _ _ hret0 hret1)
     (branches_unique_of_type_term_unique htype hterm
       _ _ _ _ _ _ _ _ _ _ hbr0 hbr1)
     (hscrut _ _ _ _ _ _ hc0 hc1).
  reflexivity.
Qed.

Definition neutral_case_empty_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral _ (tCase ci p c []) n _ _ =>
      forall md id, declared_inductive Σ ci.(ci_ind) md id ->
        id.(ind_ctors) = [] -> id.(ind_relevance) = Irrelevant ->
        ∑ nparams nctx nret nc,
          n = nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
            (normal_instance p.(puinst)) nparams nctx nret nfNil nc nfNil
  | _ => unit
  end.

Lemma normal_derivation_neutral_case_empty j (h : certified_derivation Σ j) :
    neutral_case_empty_property j.
Proof.
  induction h; cbn [neutral_case_empty_property] in *; try exact tt;
    try (destruct (mkApps (tFix mfix idx) args) eqn:em;
      cbn; try exact tt; exfalso;
      apply (f_equal head) in em; rw head_mkApps in em;
      cbn in em; discriminate em).
  - destruct brs; [|exact tt].
    intros md id hd hctors hr. exfalso.
    exact (relevance_absurd d hd e hr).
  - destruct brs; [|exact tt].
    intros md id hd hctors hr. exfalso.
    pose proof (ic_one_branch d) as eb. discriminate eb.
  - intros md id hd hctors hr.
    exists nparams, nctx, nret, nc. reflexivity.
  - exact IHh1.
Qed.

Lemma neutral_case_empty_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique)
    Γ ci p c n m A B s s' md id :
  declared_inductive Σ ci.(ci_ind) md id ->
  id.(ind_ctors) = [] -> id.(ind_relevance) = Irrelevant ->
  deep_neutral Σ Γ (tCase ci p c []) n A s ->
  deep_neutral Σ Γ (tCase ci p c []) m B s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros hd hctors hr h h'.
  destruct (normal_derivation_neutral_case_empty _ h _ _ hd hctors hr)
    as (nparams & nctx & nret & nc & ->).
  destruct (normal_derivation_neutral_case_empty _ h' _ _ hd hctors hr)
    as (nparams' & nctx' & nret' & nc' & ->).
  destruct (normal_derivation_neutral_case_empty_inv wfΣ hd hr h)
    as (ci0 & p0 & c0 & md0 & id0 & nI0 & he0 & _ & _ & _ & _ & _ &
        hd0 & _ & _ & _ & _ & hargs0 & hctx0 & hret0 & hc0).
  destruct (normal_derivation_neutral_case_empty_inv wfΣ hd hr h')
    as (ci1 & p1 & c1 & md1 & id1 & nI1 & he1 & _ & _ & _ & _ & _ &
        hd1 & _ & _ & _ & _ & hargs1 & hctx1 & hret1 & hc1).
  noconf he0. noconf he1.
  destruct hc0 as [hreturn0 hnormal0].
  destruct hc1 as [hreturn1 hnormal1].
  pose proof hd0 as hdg0. pose proof hd1 as hdg1.
  unshelve eapply declared_inductive_to_gen in hdg0, hdg1; tea.
  destruct (declared_inductive_inj hdg0 hdg1) as [<- <-].
  cbn [normal_form_eqb]. rw !eqb_refl !normal_sort_eqb_refl.
  rw (normal_form_eqb_refl _ (normal_instance p.(puinst)))
     (args_unique_of_term_unique hterm _ _ _ _ _ hctx0 hctx1)
     (context_unique_of_type_term_unique htype hterm _ _ _ _ hret0 hret1)
     (htype _ _ _ _ _ _ hreturn0 hreturn1)
     (hterm _ _ _ _ _ _ _ _ _ hnormal0 hnormal1).
  reflexivity.
Qed.

Definition neutral_case_irrel_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral Γ (tCase ci p c brs) n _ _ =>
      irrelevant_case_data Σ Γ ci p c brs ->
      ∑ nparams nctx nret nbs nc nl nr,
        n = nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
          (normal_instance p.(puinst)) nparams nctx nret nbs nc
          (nfCons nl (nfCons nr nfNil))
  | _ => unit
  end.

Lemma normal_derivation_neutral_case_irrel j
    (h : certified_derivation Σ j) : neutral_case_irrel_property j.
Proof.
  induction h; cbn [neutral_case_irrel_property] in *; try exact tt;
    try (destruct (mkApps (tFix mfix idx) args) eqn:em;
      cbn; try exact tt; exfalso;
      apply (f_equal head) in em; rw head_mkApps in em;
      cbn in em; discriminate em).
  - intro d'. exfalso.
    exact (relevance_absurd d (ic_declared d') e (ic_relevance d')).
  - intro d'.
    exists nparams, nctx, nret, nbs, nc, nl, nr. reflexivity.
  - intro d'. exfalso.
    pose proof (ic_one_branch d') as eb. discriminate eb.
  - exact IHh1.
Qed.

Lemma neutral_case_irrel_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique)
    Γ ci p c brs n m A B s s'
    (d : irrelevant_case_data Σ Γ ci p c brs) :
  deep_neutral Σ Γ (tCase ci p c brs) n A s ->
  deep_neutral Σ Γ (tCase ci p c brs) m B s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'.
  destruct (normal_derivation_neutral_case_irrel _ h d)
    as (nparams & nctx & nret & nbs & nc & nl & nr & ->).
  destruct (normal_derivation_neutral_case_irrel _ h' d)
    as (nparams' & nctx' & nret' & nbs' & nc' & nl' & nr' & ->).
  destruct (normal_derivation_neutral_case_irrel_inv h)
    as (ci0 & p0 & c0 & brs0 & d0 & nI0 & he0 & _ & _ & _ & _ & _ &
        hleft0 & hright0 & _ & _ & hargs0 & hctx0 & hret0 & hbr0 & hc0).
  destruct (normal_derivation_neutral_case_irrel_inv h')
    as (ci1 & p1 & c1 & brs1 & d1 & nI1 & he1 & _ & _ & _ & _ & _ &
        hleft1 & hright1 & _ & _ & hargs1 & hctx1 & hret1 & hbr1 & hc1).
  noconf he0. noconf he1.
  destruct (ic_components_unique d0 d1) as [[[emd eid] ecd] ebr].
  rw emd eid in hargs1.
  rw emd eid in hctx1.
  rw emd eid in hret1.
  rw emd eid ecd ebr in hbr1.
  rw -(ic_context_unique d0 d1) -(ic_left_unique d0 d1) in hleft1.
  rw -(ic_context_unique d0 d1) -(ic_right_unique d0 d1) in hright1.
  cbn [normal_form_eqb]. rw !eqb_refl !normal_sort_eqb_refl.
  rw (normal_form_eqb_refl _ (normal_instance p.(puinst)))
     (args_unique_of_term_unique hterm _ _ _ _ _ hargs0 hargs1)
     (context_unique_of_type_term_unique htype hterm _ _ _ _ hctx0 hctx1)
     (htype _ _ _ _ _ _ hret0 hret1)
     (branches_unique_of_type_term_unique htype hterm
       _ _ _ _ _ _ _ _ _ _ hbr0 hbr1)
     (hterm _ _ _ _ _ _ _ _ _ hc0 hc1)
     (htype _ _ _ _ _ _ hleft0 hleft1)
     (htype _ _ _ _ _ _ hright0 hright1).
  reflexivity.
Qed.

Definition neutral_unique_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral Γ t n A s =>
      forall m B s', deep_neutral Σ Γ t m B s' ->
        normal_form_eqb Σ n m = true
  | _ => unit
  end.

Lemma normal_derivation_neutral_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique) j
    (h : certified_derivation Σ j) : neutral_unique_property j.
Proof.
  induction h; cbn [neutral_unique_property] in *; try exact tt.
  - intros m B s' hm. eapply neutral_rel_unique; [econstructor; eassumption|exact hm].
  - intros m B s' hm. eapply neutral_const_unique; [econstructor; eassumption|exact hm].
  - intros m B0 s' hm.
    eapply (neutral_app_unique htype hterm); [exact e| | |exact hm].
    + intros nf0 nf1 Tf0 Tf1 S0 S1 hf0 hf1.
      eapply normal_form_eqb_trans;
        [apply normal_form_eqb_sym; exact (IHh2 _ _ _ hf0)|exact (IHh2 _ _ _ hf1)].
    + eapply dn_neutral_app; eassumption.
  - intros m B s' hm.
    eapply (neutral_proj_unique hterm); [| |exact hm].
    + intros nc0 nc1 Tc0 Tc1 sr0 sr1 hc0 hc1.
      eapply normal_form_eqb_trans;
        [apply normal_form_eqb_sym; exact (IHh4 _ _ _ hc0)|exact (IHh4 _ _ _ hc1)].
    + eapply dn_neutral_proj; eassumption.
  - intros m B s' hm.
    eapply (neutral_case_relevant_unique htype hterm);
      [exact d|exact e| | |exact hm].
    + intros nc0 nc1 Tc0 Tc1 si0 si1 hc0 hc1.
      eapply normal_form_eqb_trans;
        [apply normal_form_eqb_sym; exact (IHh7 _ _ _ hc0)|exact (IHh7 _ _ _ hc1)].
    + eapply dn_neutral_case; eassumption.
  - intros m B s' hm.
    eapply (neutral_case_irrel_unique htype hterm Γ ci p c brs
      _ _ _ _ _ _ d);
      [eapply dn_neutral_case_irrel; eassumption|exact hm].
  - intros m B s' hm.
    eapply (neutral_case_empty_unique htype hterm);
      [exact d|exact e|exact e0|eapply dn_neutral_case_empty; eassumption|exact hm].
  - intros m B s' hm.
    eapply (neutral_fix_unique htype hterm);
      [eapply dn_neutral_fix; eassumption|exact hm].
  - intros m B s' hm. exact (IHh1 _ _ _ hm).
Qed.

Lemma neutral_unique_of_type_term_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique) :
    NeutralNormalUnique.
Proof.
  intros Γ t A B n m s s' h hm.
  exact (normal_derivation_neutral_unique htype hterm _ h m B s' hm).
Qed.

Definition neutral_whne_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral Γ t _ _ _ => certified_derivation Σ (nj_whne Γ t)
  | _ => unit
  end.

Lemma normal_derivation_neutral_whne {j} (h : certified_derivation Σ j) :
  neutral_whne_property j.
Proof using wfΣ.
  induction h; cbn [neutral_whne_property] in *; try exact tt; try assumption.
  2:{ eapply dn_whne_case_empty; try eassumption; reflexivity. }
  eapply dn_whne_case_irrel; eassumption.
Qed.

Lemma neutral_not_value_former Γ t n A s :
  deep_neutral Σ Γ t n A s -> value_former t = false.
Proof.
  intro h. exact (whne_not_value_former _ _ (normal_derivation_neutral_whne h)).
Qed.

Definition type_whnf_property (j : normalization_judgment) : Type :=
  match j with
  | nj_type_whnf Γ A _ _ => whnf Σ Γ A
  | _ => unit
  end.

Lemma normal_derivation_type_whnf {j} (h : certified_derivation Σ j) :
  type_whnf_property j.
Proof.
  induction h; cbn [type_whnf_property] in *; try exact tt.
  - apply dn_whnf_sort.
  - apply dn_whnf_prod.
  - apply dn_whnf_ind.
  - now apply dn_whnf_ne.
Qed.

Lemma normal_whnf_sort_unique Γ s S n m nS mS U V :
  deep_normal_whnf Σ Γ (tSort s) n (tSort S) nS U ->
  deep_normal_whnf Σ Γ (tSort s) m (tSort S) mS V ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'. depelim h; depelim h'; try apply normal_form_eqb_refl.
  all: try (match goal with
       | H : whne Σ _ (tSort _) |- _ =>
           pose proof (whne_not_value_former _ _ H) as hv;
           discriminate hv
       end).
  all: match goal with
       | H : certified_derivation Σ (nj_neutral _ (tSort _) _ _ _) |- _ =>
           pose proof (normal_derivation_neutral_whne H) as hw;
           pose proof (whne_not_value_former _ _ hw) as hv;
           discriminate hv
       end.
Qed.

Lemma normal_whnf_product_unique (htype : TypeNormalUnique)
    Γ na sA sB A B S n m nS mS U V :
  deep_normal_whnf Σ Γ (tProd na sA sB A B) n (tSort S) nS U ->
  deep_normal_whnf Σ Γ (tProd na sA sB A B) m (tSort S) mS V ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'. depelim h; depelim h'.
  all: try (match goal with
       | H : certified_derivation Σ (nj_neutral _ (tProd _ _ _ _ _) _ _ _) |- _ =>
           pose proof (normal_derivation_neutral_whne H) as hw;
           pose proof (whne_not_value_former _ _ hw) as hv;
           discriminate hv
       end).
  cbn [normal_form_eqb]. rw eqb_refl !normal_sort_eqb_refl.
  rw (htype _ _ _ _ _ _ h2 h'2) (htype _ _ _ _ _ _ h3 h'3).
  reflexivity.
Qed.

Lemma normal_whnf_ind_unique (hargs : ArgsNormalUnique)
    Γ i u args S n m nS mS U V :
  deep_normal_whnf Σ Γ (tInd i u args) n (tSort S) nS U ->
  deep_normal_whnf Σ Γ (tInd i u args) m (tSort S) mS V ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'. depelim h; depelim h'.
  all: try (match goal with
       | H : certified_derivation Σ (nj_neutral _ (tInd _ _ _) _ _ _) |- _ =>
           pose proof (normal_derivation_neutral_whne H) as hw;
           pose proof (whne_not_value_former _ _ hw) as hv;
           discriminate hv
       end).
  pose proof d as dg. pose proof d0 as dg0.
  unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
  destruct (declared_inductive_inj dg dg0) as [<- <-].
  cbn [normal_form_eqb]. rw eqb_refl (normal_form_eqb_refl _ (normal_instance u)).
  exact (hargs _ _ _ _ _ h2 h'2).
Qed.

Lemma normal_whnf_function_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique)
    Γ f na sA sB A B n m nA mA s s' :
  deep_normal_whnf Σ Γ f n (tProd na sA sB A B) nA s ->
  deep_normal_whnf Σ Γ f m (tProd na sA sB A B) mA s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'. depelim h; depelim h'; try contradiction.
  cbn [normal_form_eqb]. rw eqb_refl !normal_sort_eqb_refl.
  rw (htype _ _ _ _ _ _ h1 h'1)
     (htype _ _ _ _ _ _ h2 h'2)
     (hterm _ _ _ _ _ _ _ _ _ h3 h'3).
  reflexivity.
Qed.

Lemma normal_whnf_construct_unique (hargs : ArgsNormalUnique)
    Γ i k u args ind v params n m nI mI s s' :
  deep_normal_whnf Σ Γ (tConstruct i k u args) n
    (tInd ind v params) nI s ->
  deep_normal_whnf Σ Γ (tConstruct i k u args) m
    (tInd ind v params) mI s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'. depelim h; depelim h'; try contradiction.
  all: try (match goal with
       | H : certified_derivation Σ (nj_neutral _ (tConstruct _ _ _ _) _ _ _) |- _ =>
           pose proof (neutral_not_value_former _ _ _ _ _ H) as hv;
           discriminate hv
       end).
  all: try head_absurd.
  1:{ pose proof d as dg. pose proof d0 as dg0.
      unshelve eapply declared_constructor_to_gen in dg, dg0; tea.
      destruct (declared_constructor_inj dg dg0) as [-> [-> ->]].
      cbn [normal_form_eqb].
      rw !eqb_refl (normal_form_eqb_refl _ (normal_instance u)).
      exact (hargs _ _ _ _ _ h2 h'2). }
  all: try (exfalso;
    pose proof (declared_constructor_inductive' d) as dg;
    pose proof (declared_constructor_inductive' d0) as dg0;
    unshelve eapply declared_inductive_to_gen in dg, dg0; tea;
    destruct (declared_inductive_inj dg dg0) as [_ ->];
    congruence).
  pose proof d as dg. pose proof d0 as dg0.
  unshelve eapply declared_constructor_to_gen in dg, dg0; tea.
  destruct (declared_constructor_inj dg dg0) as [-> [-> ->]].
  cbn [normal_form_eqb].
  rw !eqb_refl (normal_form_eqb_refl _ (normal_instance v)).
  exact (hargs _ _ _ _ _ h2 h'2).
Qed.

Lemma normal_whnf_cofix_unique
    (hargs : ArgsNormalUnique) (hmfix : MfixNormalUnique)
    (hspine : SpineNormalUnique)
    Γ mfix idx args i u params n m nI mI s s' :
  deep_normal_whnf Σ Γ (mkApps (tCoFix mfix idx) args) n
    (tInd i u params) nI s ->
  deep_normal_whnf Σ Γ (mkApps (tCoFix mfix idx) args) m
    (tInd i u params) mI s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'. depelim h; depelim h'; try contradiction.
  all: try (match goal with
    | H : mkApps (tCoFix _ _) _ = tConstruct _ _ _ _ |- _ =>
        apply (f_equal head) in H; rw head_mkApps in H; cbn in H; discriminate H
    | H : tConstruct _ _ _ _ = mkApps (tCoFix _ _) _ |- _ =>
        apply (f_equal head) in H; rw head_mkApps in H; cbn in H; discriminate H
    end).
  1:{ pose proof d as dg. pose proof d0 as dg0.
      unshelve eapply declared_constructor_to_gen in dg, dg0; tea.
      destruct (declared_constructor_inj dg dg0) as [-> [-> ->]].
      cbn [normal_form_eqb].
      rw !eqb_refl (normal_form_eqb_refl _ (normal_instance u)).
      exact (hargs _ _ _ _ _ h2 h'2). }
  1:{ exfalso.
      pose proof (declared_constructor_inductive' d) as dg.
      pose proof d0 as dg0.
      unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
      destruct (declared_inductive_inj dg dg0) as [_ ->].
      congruence. }
  1:{ exfalso. pose proof (normal_derivation_neutral_whne h'2) as hw.
      exact (whne_not_mkApps_cofix _ _ _ _ hw). }
  all: try (exfalso; match goal with
    | H : certified_derivation Σ (nj_neutral _ (mkApps (tCoFix _ _) _) _ _ _) |- _ =>
        pose proof (normal_derivation_neutral_whne H) as hw;
        exact (whne_not_mkApps_cofix _ _ _ _ hw)
    end).
  1:{ exfalso.
      pose proof d as dg.
      pose proof (declared_constructor_inductive' d0) as dg0.
      unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
      destruct (declared_inductive_inj dg dg0) as [_ ->].
      congruence. }
  destruct (mkApps_eq_inj H eq_refl eq_refl) as [eh ea].
  noconf eh. subst args0.
  destruct (mkApps_eq_inj H0 eq_refl eq_refl) as [eh ea].
  noconf eh. subst args1.
  assert (decl = decl0) by congruence. subst decl0.
  cbn [normal_form_eqb]. rw eqb_refl.
  rw (hmfix _ _ _ _ _ h2 h'2)
     (hspine _ _ _ _ _ _ _ _ _ h3 h'3).
  reflexivity.
Qed.

Lemma normal_whnf_record_unique (hargs : ArgsNormalUnique)
    Γ t i u params n m nI mI s s' md id cd
    (drec : declared_constructor Σ (i, 0) md id cd)
    (erec : eta_record id = true) :
  deep_normal_whnf Σ Γ t n (tInd i u params) nI s ->
  deep_normal_whnf Σ Γ t m (tInd i u params) mI s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'. depelim h.
  1:{ exfalso.
      pose proof (declared_constructor_inductive' drec) as dg.
      pose proof (declared_constructor_inductive' d) as dg0.
      unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
      destruct (declared_inductive_inj dg dg0) as [_ ->].
      congruence. }
  2:{ exfalso.
      pose proof (declared_constructor_inductive' drec) as dg.
      pose proof d as dg0.
      unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
      destruct (declared_inductive_inj dg dg0) as [_ ->].
      congruence. }
  2:{ exfalso.
      specialize (e i u params md id eq_refl
        (declared_constructor_inductive' drec)).
      congruence. }
  depelim h'; try contradiction.
  1:{ exfalso.
      pose proof (declared_constructor_inductive' drec) as dg.
      pose proof (declared_constructor_inductive' d0) as dg0.
      unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
      destruct (declared_inductive_inj dg dg0) as [_ ->].
      congruence. }
  2:{ exfalso.
      pose proof (declared_constructor_inductive' drec) as dg.
      pose proof d0 as dg0.
      unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
      destruct (declared_inductive_inj dg dg0) as [_ ->].
      congruence. }
  2:{ exfalso.
      specialize (e0 i u params md id eq_refl
        (declared_constructor_inductive' drec)).
      congruence. }
  pose proof d as dg. pose proof d0 as dg0.
  unshelve eapply declared_constructor_to_gen in dg, dg0; tea.
  destruct (declared_constructor_inj dg dg0) as [-> [-> ->]].
  cbn [normal_form_eqb].
  rw !eqb_refl (normal_form_eqb_refl _ (normal_instance u)).
  exact (hargs _ _ _ _ _ h2 h'2).
Qed.

Lemma normal_whnf_neutral_unique (hneutral : NeutralNormalUnique)
    Γ t A n m mA s' B r :
  deep_neutral Σ Γ t n B r ->
  (match A with tProd _ _ _ _ _ => False | _ => True end) ->
  (forall i u args md id, A = tInd i u args ->
    declared_inductive Σ i md id -> eta_record id = false) ->
  deep_normal_whnf Σ Γ t m A mA s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros hn hp he hm. depelim hm; try contradiction.
  all: try (pose proof (neutral_not_value_former _ _ _ _ _ hn) as hv;
    discriminate hv).
  all: try (exfalso;
    pose proof (normal_derivation_neutral_whne hn) as hw;
    exact (whne_not_mkApps_cofix _ _ _ _ hw)).
  - exfalso.
    specialize (he ind u params mdecl idecl eq_refl
      (declared_constructor_inductive' d)).
    congruence.
  - exact (hneutral _ _ _ _ _ _ _ _ hn hm2).
Qed.

Definition NormalWhnfUnique : Type :=
  forall Γ t A n m nA mA s s',
    deep_normal_whnf Σ Γ t n A nA s ->
    deep_normal_whnf Σ Γ t m A mA s' ->
    normal_form_eqb Σ n m = true.

Definition normal_whnf_unique_property (j : normalization_judgment) : Type :=
  match j with
  | nj_normal_whnf Γ t n A nA s =>
      forall m mA s', deep_normal_whnf Σ Γ t m A mA s' ->
        normal_form_eqb Σ n m = true
  | _ => unit
  end.

Lemma normal_derivation_normal_whnf_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique)
    (hneutral : NeutralNormalUnique) j
    (h : certified_derivation Σ j) : normal_whnf_unique_property j.
Proof.
  induction h; cbn [normal_whnf_unique_property] in *; try exact tt.
  all: intros candidate candidateA candidateSort hc.
  - eapply normal_whnf_sort_unique;
      [eapply dn_normal_sort; eassumption|exact hc].
  - eapply normal_whnf_product_unique;
      [exact htype|eapply dn_normal_prod; eassumption|exact hc].
  - eapply normal_whnf_function_unique;
      [exact htype|exact hterm|eapply dn_normal_fun; eassumption|exact hc].
  - eapply normal_whnf_ind_unique;
      [exact (args_unique_of_term_unique hterm)|
       eapply dn_normal_ind; eassumption|exact hc].
  - eapply normal_whnf_construct_unique;
      [exact (args_unique_of_term_unique hterm)|
       eapply dn_normal_construct; eassumption|exact hc].
  - eapply normal_whnf_record_unique;
      [exact (args_unique_of_term_unique hterm)|exact d|exact e|
       eapply dn_normal_record; eassumption|exact hc].
  - eapply normal_whnf_cofix_unique;
      [exact (args_unique_of_term_unique hterm)|
       exact (mfix_unique_of_type_term_unique htype hterm)|
       exact (spine_unique_of_type_term_unique htype hterm)|
       eapply dn_normal_cofix; eassumption|exact hc].
  - eapply normal_whnf_neutral_unique;
      [exact hneutral|exact h2|exact y|exact e|exact hc].
Qed.

Lemma normal_whnf_unique_of_type_term_neutral
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique)
    (hneutral : NeutralNormalUnique) : NormalWhnfUnique.
Proof.
  intros Γ t A n m nA mA s s' h hm.
  exact (normal_derivation_normal_whnf_unique htype hterm hneutral
    _ h m mA s' hm).
Qed.

Definition normal_unique_property (j : normalization_judgment) : Type :=
  match j with
  | nj_normal Γ t n A nA s =>
      forall m mA s', deep_normal Σ Γ t m A mA s' ->
        normal_form_eqb Σ n m = true
  | _ => unit
  end.

Lemma normal_derivation_normal_unique
    (htype : TypeNormalUnique) (hwhnf : NormalWhnfUnique) j
    (h : certified_derivation Σ j) : normal_unique_property j.
Proof.
  induction h; cbn [normal_unique_property] in *; try exact tt.
  all: intros candidate candidateA candidateSort hc; depelim hc.
  1:{ assert (A' = A'0) as ea
        by (eapply red_type_representative_unique; eassumption).
      subst A'0.
      assert (t' = t'0) as et
        by (eapply red_term_representative_unique; eassumption).
      subst t'0.
      exact (hwhnf _ _ _ _ _ _ _ _ _ h3 hc3). }
  1:{ exfalso.
      pose proof (normal_derivation_type_sorting Σ _ h1) as ts.
      pose proof (normal_derivation_type_sorting Σ _ hc) as tp.
      pose proof (sort_is_prop_unique ts tp) as ep.
      cbn in ep. congruence. }
  1:{ exfalso.
      pose proof (normal_derivation_type_sorting Σ _ h) as tp.
      pose proof (normal_derivation_type_sorting Σ _ hc1) as ts.
      pose proof (sort_is_prop_unique tp ts) as ep.
      cbn in ep. congruence. }
  cbn [normal_form_eqb].
  exact (htype _ _ _ _ _ _ h hc).
Qed.

Lemma normal_unique_of_type_whnf_unique
    (htype : TypeNormalUnique) (hwhnf : NormalWhnfUnique) :
    DeepNormalUnique.
Proof.
  intros Γ t A n m nA mA s s' h hm.
  exact (normal_derivation_normal_unique htype hwhnf _ h m mA s' hm).
Qed.

(** Getting there goes through "a weak-head normal form does not step", and
    that statement is NOT a corollary of determinism: it has to be proved
    together with uniqueness, in one induction over [certified_derivation].

    The reason is a single pair of rules.  [dn_whne_case_irrel] leaves an
    irrelevant case stuck because the two sides of its branch comparison
    have normal forms that [normal_form_eqb] separates, and [dn_iota_irrel]
    contracts the same node because they have normal forms it identifies.
    Ruling that out means knowing that [ic_left] and [ic_right] have ONE
    normal form up to the comparison, which is uniqueness at a subterm.
    [ic_left_unique] and [ic_right_unique] supply the other half, that the
    two rules are comparing the same two terms, and
    [normal_form_eqb_compat] then turns the two verdicts into one. *)

(** Inferred types can differ by reduction even when their normal forms
    agree.  The neutral and spine cases therefore retain a common weak-head
    reduct as part of the induction hypothesis. *)
Definition whred_joinable Γ (A B : term) : Type :=
  ∑ C, whred Σ Γ A C × whred Σ Γ B C.

Lemma whred_trans {Γ t u v} :
  whred Σ Γ t u -> whred Σ Γ u v -> whred Σ Γ t v.
Proof.
  unfold whred. intros h1 h2. remember (nj_red Γ t u) as j eqn:ej.
  revert t u ej h2.
  induction h1; intros tt uu ej h2; noconf ej.
  - exact h2.
  - eapply dn_red_step; [exact h1_1|exact (IHh1_2 _ _ eq_refl h2)].
Qed.

Lemma whred_prefix {Γ t u v} :
  whred Σ Γ t u -> whred Σ Γ t v ->
  whred Σ Γ u v + whred Σ Γ v u.
Proof.
  unfold whred. intros h1. remember (nj_red Γ t u) as j eqn:ej.
  revert t u v ej.
  induction h1; intros tt uu vv ej h2; noconf ej.
  - left. exact h2.
  - depelim h2.
    + right. eapply dn_red_step; [exact h1_1|exact h1_2].
    + pose proof (weak_head_step_unique _ _ _ _ h1_1 h2_1) as e.
      subst. exact (IHh1_2 _ _ _ eq_refl h2_2).
Qed.

Lemma whred_joinable_refl {Γ A} : whred_joinable Γ A A.
Proof. exists A. split; apply dn_red_refl. Qed.

Lemma whred_joinable_sym {Γ A B} :
  whred_joinable Γ A B -> whred_joinable Γ B A.
Proof. intros [C [h1 h2]]. exists C. split; assumption. Qed.

Lemma whred_joinable_red_l {Γ A A' B} :
  whred Σ Γ A A' -> whred_joinable Γ A B ->
  whred_joinable Γ A' B.
Proof.
  intros r [C [h1 h2]]. destruct (whred_prefix r h1) as [h|h].
  - exists C. split; assumption.
  - exists A'. split; [apply dn_red_refl|exact (whred_trans h2 h)].
Qed.

Lemma whred_joinable_red_r {Γ A B B'} :
  whred Σ Γ B B' -> whred_joinable Γ A B ->
  whred_joinable Γ A B'.
Proof.
  intros r h. apply whred_joinable_sym.
  apply (whred_joinable_red_l r).
  now apply whred_joinable_sym.
Qed.

Lemma whred_joinable_tProd {Γ na sA sB A B na' sA' sB' A' B'} :
  whred_joinable Γ (tProd na sA sB A B)
    (tProd na' sA' sB' A' B') ->
  tProd na sA sB A B = tProd na' sA' sB' A' B'.
Proof.
  intros [C [h1 h2]].
  pose proof (red_from_value_former Γ (tProd na sA sB A B) C
    eq_refl h1) as e1.
  pose proof (red_from_value_former Γ (tProd na' sA' sB' A' B') C
    eq_refl h2) as e2.
  congruence.
Qed.

Lemma whred_joinable_tSort {Γ s s'} :
  whred_joinable Γ (tSort s) (tSort s') -> s = s'.
Proof.
  intros [C [h1 h2]].
  pose proof (red_from_sort h1) as e1.
  pose proof (red_from_sort h2) as e2.
  congruence.
Qed.

Lemma whred_joinable_tInd {Γ i u args i' u' args'} :
  whred_joinable Γ (tInd i u args) (tInd i' u' args') ->
  tInd i u args = tInd i' u' args'.
Proof.
  intros [C [h1 h2]].
  pose proof (red_from_value_former Γ (tInd i u args) C
    eq_refl h1) as e1.
  pose proof (red_from_value_former Γ (tInd i' u' args') C
    eq_refl h2) as e2.
  congruence.
Qed.

Definition determinism_property (j : normalization_judgment) : Type :=
  match j with
  | nj_step Γ t _ => whnf Σ Γ t -> False
  | nj_whne Γ t | nj_whnf Γ t =>
      forall u, whred1 Σ Γ t u -> False
  | nj_red Γ t u =>
      forall v, (forall w, whred1 Σ Γ u w -> False) ->
        whred Σ Γ t v -> whnf Σ Γ v -> u = v
  | nj_red_type Γ A A' _ =>
      forall A'' s', deep_red_type Σ Γ A A'' s' -> A' = A''
  | nj_red_term Γ t t' A _ =>
      forall t'' s', deep_red_term Σ Γ t t'' A s' -> t' = t''
  | nj_type Γ A n s =>
      forall m s', deep_type Σ Γ A m s' -> normal_form_eqb Σ n m = true
        × normal_sort_eqb Σ s s' = true
  | nj_type_whnf Γ A n s =>
      forall m s', deep_type_whnf Σ Γ A m s' ->
        normal_form_eqb Σ n m = true × normal_sort_eqb Σ s s' = true
  | nj_normal Γ t n A nA s =>
      (forall m mA s', deep_normal Σ Γ t m A mA s' ->
        normal_form_eqb Σ n m = true × normal_form_eqb Σ nA mA = true
        × normal_sort_eqb Σ s s' = true)
      × (forall mA s', deep_type Σ Γ A mA s' ->
          normal_form_eqb Σ nA mA = true × normal_sort_eqb Σ s s' = true)
  | nj_normal_whnf Γ t n A nA s =>
      (forall m mA s', deep_normal_whnf Σ Γ t m A mA s' ->
        normal_form_eqb Σ n m = true × normal_form_eqb Σ nA mA = true
        × normal_sort_eqb Σ s s' = true)
      × (forall mA s', deep_type_whnf Σ Γ A mA s' ->
          normal_form_eqb Σ nA mA = true × normal_sort_eqb Σ s s' = true)
  | nj_neutral Γ t n A _ =>
      forall m B s', deep_neutral Σ Γ t m B s' ->
        normal_form_eqb Σ n m = true × whred_joinable Γ A B
  | nj_spine Γ h T args n U =>
      forall m V, deep_spine Σ Γ h T args m V ->
        normal_form_eqb Σ n m = true × whred_joinable Γ U V
  | nj_args Γ args Δ n =>
      forall m, deep_args Σ Γ args Δ m -> normal_form_eqb Σ n m = true
  | nj_context Γ Δ n =>
      forall m, deep_context Σ Γ Δ m -> normal_form_eqb Σ n m = true
  | nj_branches Γ ci md id p k ctors brs n =>
      forall m, deep_branches Σ Γ ci md id p k ctors brs m ->
        normal_form_eqb Σ n m = true
  | nj_mfix Γ Ξ defs n =>
      forall m, deep_mfix Σ Γ Ξ defs m -> normal_form_eqb Σ n m = true
  end.

End Complete.

(** Simultaneous weak-head determinism and normal-form uniqueness. *)
Ltac relevance_clash_det :=
  exfalso;
  match goal with
  | Hd : declared_inductive _ _ _ ?id, Hr : ind_relevance ?id = Relevant,
    D : irrelevant_case_data _ _ _ _ _ _ |- _ =>
      exact (relevance_absurd Hd (ic_declared D) Hr (ic_relevance D))
  end.

Section Det.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ).

Theorem normal_derivation_determinism j
    (h : certified_derivation Σ j) : @determinism_property cf Σ j.
Proof.
  induction h; cbn [determinism_property] in *; try exact tt.
  all: try solve [intro hw; eapply beta_not_whnf; exact hw].
  all: try solve [intro hw; eapply zeta_not_whnf; exact hw].
  all: try solve [intro hw; eapply delta_not_whnf; eassumption].
  all: try solve [intro hw; eapply (fix_contraction_not_whnf wfΣ hNorm hInj);
    eassumption].
  all: try solve [intro hw; eapply (fix_argument_not_whnf wfΣ hNorm hInj);
    eassumption].
  all: try solve [intro hw; eapply relevant_iota_not_whnf; eassumption].
  all: try solve [intro hw; eapply (irrelevant_iota_not_whnf_local wfΣ);
    eassumption].
  all: try solve [intro hw;
    eapply (irrelevant_iota_not_whnf_local wfΣ d nl nr);
    [intros m s' hm; exact (fst (IHh1 m s' hm))|
     intros m s' hm; exact (fst (IHh2 m s' hm))|
     exact e|exact hw]].
  all: try solve [intro hw; eapply relevant_cofix_case_not_whnf; eassumption].
  all: try solve [intro hw; eapply cofix_projection_not_whnf; exact hw].
  all: try solve [intro hw; eapply constructor_projection_not_whnf; exact hw].
  all: try solve [intro hw; eapply application_not_whnf_of_function;
    [exact IHh|exact hw]].
  all: try solve [intro hw; eapply relevant_case_not_whnf_of_scrutinee;
    eassumption].
  all: try solve [intro hw; eapply projection_not_whnf_of_scrutinee;
    eassumption].
  all: try solve [intro hw; depelim hw; depelim hw;
    try head_absurd; congruence].
  all: try solve [intros u hu;
    pose proof (step_not_value_former _ _ _ hu) as hv;
    discriminate hv].
  all: try solve [intros u hu; depelim hu; congruence].
  all: try solve [intros v hns hr hv; depelim hr;
    [reflexivity|exfalso; eauto]].
  all: try solve [intros v0 hns hr hv; depelim hr;
    [exfalso; exact (IHh1 hv)|];
    pose proof (weak_head_step_unique wfΣ _ _ _ _ h1 hr1) as ->;
    exact (IHh2 _ hns hr2 hv)].
  all: try solve [intros w hu; depelim hu;
    try head_absurd; congruence].
  all: try solve [intros w hu; depelim hu;
    pose proof d as dg; pose proof d0 as dg0;
    unshelve eapply declared_constant_to_gen in dg, dg0; tea;
    rw (declared_constant_inj _ _ dg dg0) in e; congruence].
  all: try solve [intros w hu;
    eapply (irrelevant_case_stuck_no_step_local wfΣ);
    eassumption].
  all: try solve [intros w hu;
    eapply (irrelevant_case_stuck_no_step_local wfΣ d nl nr);
    [intros m s' hm; exact (fst (IHh1 m s' hm))|
     intros m s' hm; exact (fst (IHh2 m s' hm))|
     exact e|exact hu]].
  all: try solve [intros w hu; depelim hu; try head_absurd;
    try congruence;
    try (pose proof (whne_not_value_former _ _ h) as hv; discriminate hv);
    try (exfalso; eapply IHh; eassumption);
    try (exfalso; unfold isFixApp in e;
      rw head_mkApps in e; discriminate e)].
  1:{ intros w hu; depelim hu; try head_absurd; try congruence.
      pose proof d as dg. pose proof d0 as dg0.
      unshelve eapply declared_constant_to_gen in dg, dg0; tea.
      rw (declared_constant_inj _ _ dg dg0) in e. congruence. }
  1:{ intros w hu; depelim hu; try head_absurd; try congruence;
      try (exfalso; eapply IHh; eassumption).
      all: try (pose proof (whne_not_value_former _ _ h) as hv;
        discriminate hv).
      all: apply (f_equal head) in H;
        rw (head_tapp (mk_app_annot na sA sB A B a) f) head_mkApps in H;
        unfold isFixApp in e; rw H in e; discriminate e. }
  1:{ intros w hu; depelim hu; try relevance_clash_det;
      try head_absurd; try congruence;
      try (exfalso; eapply IHh; eassumption).
      all: try (pose proof (whne_not_value_former _ _ h) as hv;
        discriminate hv).
      all: try (exfalso; eapply whne_not_mkApps_cofix; eassumption).
      all: try (exfalso; eapply IHh; eassumption).
      exact (relevance_absurd wfΣ d (ic_declared d0) e
        (ic_relevance d0)). }
  1:{ intros w hu; depelim hu; try head_absurd;
      try congruence; try relevance_clash_det.
      all: try (match goal with
        | D : irrelevant_case_data _ _ _ _ _ ?brs,
          E : ?brs = [] |- _ =>
            pose proof (ic_one_branch D) as eb; congruence
        end).
      all: exact (relevance_absurd wfΣ d0 d e2 e). }
  1:{ intros w hu; depelim hu; try head_absurd;
      try congruence;
      try (exfalso; eapply IHh; eassumption).
      all: try (pose proof (whne_not_value_former _ _ h) as hv;
        discriminate hv).
      all: try (exfalso; eapply whne_not_mkApps_cofix; eassumption).
      all: try (exfalso; eapply IHh; eassumption). }
  1:{ intros w hu; depelim hu; try head_absurd; try congruence.
      all: match goal with
        | H : tFix ?mf0 ?ix0 = mkApps (tFix ?mf ?ix) ?xs |- _ =>
          change (mkApps (tFix mf0 ix0) [] =
            mkApps (tFix mf ix) xs) in H
        end;
        apply mkApps_notApp_inj in H as [he ha];
        [|reflexivity|reflexivity]; noconf he;
        cbn in ha; try subst args; try congruence;
        destruct pre; cbn in ha; discriminate ha. }
  1:{ intros w hu. exfalso.
      destruct (normal_derivation_step_fix _ hu _ _ _ _ _ eq_refl e)
        as [hlt _].
      rw nth_error_None in e0. len in e0. lia. }
  1:{ intros w hu. exfalso.
      destruct (normal_derivation_step_fix_cases _ hu _ _ _ _ _ eq_refl e)
        as [a0 [hnth [_ hcase]]].
      rw nth_error_map hnth in e0. cbn in e0. noconf e0.
      destruct hcase as [hc|[a' hstep]]; [|exact (IHh _ hstep)].
      unfold is_constructor in hc. rw nth_error_map hnth in hc.
      cbn in hc.
      pose proof (whne_not_value_former _ _ h) as hv.
      pose proof (isConstruct_app_value_former _ hc) as hvt.
      congruence. }
  1:{ intros w hu. exfalso.
      destruct (normal_derivation_step_fix_cases _ hu _ _ _ _ _ eq_refl e)
        as [a0 [hnth [[Targ' [hT' hrel]] _]]].
      rw e0 in hnth. noconf hnth.
      exact (term_relevance_unique wfΣ hNorm hInj hT' t hrel i). }
  1: exact IHh.
  1:{ intros A'' s' hr. depelim hr.
      eapply IHh1; [exact IHh2|eassumption|eassumption]. }
  1:{ intros t'' s' hr. depelim hr.
      eapply IHh1; [exact IHh2|eassumption|eassumption]. }
  1:{ intros m s' hm. depelim hm.
      assert (A' = A'0) as -> by (eapply IHh1; eassumption).
      eapply IHh2; eassumption. }
  1:{ intros m s' hm. depelim hm.
      - split; [apply normal_form_eqb_refl|].
        eapply normal_sort_eqb_trans; [exact e|].
        apply normal_sort_eqb_sym. exact e0.
      - exfalso.
        match goal with
        | H : certified_derivation Σ (nj_neutral _ (tSort _) _ _ _) |- _ =>
          pose proof (neutral_not_value_former wfΣ _ _ _ _ _ H) as hv;
          discriminate hv
        end. }
  1:{ intros m s' hm. depelim hm.
      - destruct (IHh1 _ _ hm1) as [ea _].
        destruct (IHh2 _ _ hm2) as [eb _].
        split.
        + cbn [normal_form_eqb].
          rw !eqb_refl !normal_sort_eqb_refl ea eb.
          reflexivity.
        + eapply normal_sort_eqb_trans; [exact e|].
          apply normal_sort_eqb_sym. exact e0.
      - exfalso.
        match goal with
        | H : certified_derivation Σ (nj_neutral _ (tProd _ _ _ _ _) _ _ _) |- _ =>
          pose proof (neutral_not_value_former wfΣ _ _ _ _ _ H) as hv;
          discriminate hv
        end. }
  1:{ intros m s' hm. depelim hm.
      - pose proof d as dg. pose proof d0 as dg0.
        unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
        destruct (declared_inductive_inj dg dg0) as [<- <-].
        split.
        + cbn [normal_form_eqb].
          rw !eqb_refl (normal_form_eqb_refl _ (normal_instance u)).
          exact (IHh _ hm).
        + eapply normal_sort_eqb_trans; [exact e|].
          apply normal_sort_eqb_sym. exact e0.
      - exfalso.
        match goal with
        | H : certified_derivation Σ (nj_whne _ (tInd _ _ _)) |- _ =>
          pose proof (whne_not_value_former _ _ H) as hv;
          discriminate hv
        end. }
  1:{ intros m s'' hm. depelim hm;
      try (pose proof (whne_not_value_former _ _ h1) as hv;
        discriminate hv).
      destruct (IHh2 _ _ _ hm2) as [en ej].
      pose proof (whred_joinable_tSort ej) as es.
      subst s'0. split; [exact en|].
      eapply normal_sort_eqb_trans; [exact e|].
      apply normal_sort_eqb_sym. eassumption. }
  1:{ split.
      - intros m mA s' hm. depelim hm.
        + assert (A' = A'0) as ea by (eapply IHh1; eassumption).
          subst A'0.
          assert (t' = t'0) as et by (eapply IHh2; eassumption).
          subst t'0.
          exact (fst IHh3 _ _ _ hm3).
        + exfalso.
          pose proof (normal_derivation_type_sorting Σ _ h1) as ts.
          pose proof (normal_derivation_type_sorting Σ _ hm) as tp.
          pose proof (sort_is_prop_unique wfΣ hNorm hInj ts tp) as ep.
          cbn in ep. congruence.
      - intros mA s' hm. depelim hm.
        assert (A' = A'0) as ea by (eapply IHh1; eassumption).
        subst A'0. exact (snd IHh3 _ _ hm2). }
  1:{ split.
      - intros m mA s' hm. depelim hm.
        + exfalso.
          pose proof (normal_derivation_type_sorting Σ _ h) as tp.
          pose proof (normal_derivation_type_sorting Σ _ hm1) as ts.
          pose proof (sort_is_prop_unique wfΣ hNorm hInj tp ts) as ep.
          cbn in ep. congruence.
        + destruct (IHh _ _ hm) as [en es].
          cbn [normal_form_eqb].
          split; [exact en|split; [exact en|apply normal_sort_eqb_refl]].
      - intros mA s' hm. exact (IHh _ _ hm). }
  1:{ split; [|exact IHh].
      intros m mA s' hm. depelim hm.
      - destruct (IHh _ _ hm) as [_ es].
        split; [apply normal_form_eqb_refl|].
        split; [apply normal_form_eqb_refl|exact es].
      - exfalso.
        match goal with
        | H : certified_derivation Σ (nj_neutral _ (tSort _) _ _ _) |- _ =>
          pose proof (neutral_not_value_former wfΣ _ _ _ _ _ H) as hv;
          discriminate hv
        end. }
  1:{ split; [|exact IHh1].
      intros m mA s' hm. depelim hm.
      - destruct (IHh2 _ _ hm2) as [ea _].
        destruct (IHh3 _ _ hm3) as [eb _].
        destruct (IHh1 _ _ hm1) as [_ es].
        split.
        + cbn [normal_form_eqb].
          rw !eqb_refl !normal_sort_eqb_refl ea eb.
          reflexivity.
        + split; [apply normal_form_eqb_refl|exact es].
      - exfalso.
        match goal with
        | H : certified_derivation Σ (nj_neutral _ (tProd _ _ _ _ _) _ _ _) |- _ =>
          pose proof (neutral_not_value_former wfΣ _ _ _ _ _ H) as hv;
          discriminate hv
        end. }
  1:{ split.
      - intros m mA s' hm. depelim hm.
        + destruct (IHh1 _ _ hm1) as [ea _].
          destruct (IHh2 _ _ hm2) as [eb _].
          destruct (fst IHh3 _ _ _ hm3) as [ef _].
          split.
          * cbn [normal_form_eqb].
            rw !eqb_refl !normal_sort_eqb_refl ea eb ef.
            reflexivity.
          * split.
            -- cbn [normal_form_eqb].
               rw !eqb_refl !normal_sort_eqb_refl ea eb.
               reflexivity.
            -- eapply normal_sort_eqb_trans; [exact e|].
               apply normal_sort_eqb_sym. exact e0.
        + exfalso. exact y.
      - intros mA s' hm. depelim hm.
        + destruct (IHh1 _ _ hm1) as [ea _].
          destruct (IHh2 _ _ hm2) as [eb _].
          split.
          * cbn [normal_form_eqb].
            rw !eqb_refl !normal_sort_eqb_refl ea eb.
            reflexivity.
          * eapply normal_sort_eqb_trans; [exact e|].
            apply normal_sort_eqb_sym. exact e0.
        + exfalso.
          pose proof (neutral_not_value_former wfΣ _ _ _ _ _ hm2)
            as hv. discriminate hv. }
  1:{ split; [|exact IHh1].
      intros m mA s' hm. depelim hm.
      - pose proof d as dg. pose proof d0 as dg0.
        unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
        destruct (declared_inductive_inj dg dg0) as [<- <-].
        destruct (IHh1 _ _ hm1) as [_ es].
        split.
        + cbn [normal_form_eqb].
          rw eqb_refl (normal_form_eqb_refl _ (normal_instance u)).
          exact (IHh2 _ hm2).
        + split; [apply normal_form_eqb_refl|exact es].
      - exfalso.
        match goal with
        | H : certified_derivation Σ (nj_neutral _ (tInd _ _ _) _ _ _) |- _ =>
          pose proof (neutral_not_value_former wfΣ _ _ _ _ _ H) as hv;
          discriminate hv
        end. }
  1:{ split; [|exact IHh1].
      intros m mA s' hm. depelim hm.
      - pose proof d as dg. pose proof d0 as dg0.
        unshelve eapply declared_constructor_to_gen in dg, dg0; tea.
        destruct (declared_constructor_inj dg dg0) as [-> [-> ->]].
        destruct (IHh1 _ _ hm1) as [en es].
        split.
        + cbn [normal_form_eqb].
          rw !eqb_refl (normal_form_eqb_refl _ (normal_instance u)).
          exact (IHh2 _ hm2).
        + split; assumption.
      - exfalso.
        pose proof (declared_constructor_inductive' d) as dg.
        pose proof (declared_constructor_inductive' d0) as dg0.
        unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
        destruct (declared_inductive_inj dg dg0) as [_ ->].
        congruence.
      - exfalso. head_absurd.
      - exfalso.
        match goal with
        | H : certified_derivation Σ (nj_neutral _ (tConstruct _ _ _ _) _ _ _) |- _ =>
          pose proof (neutral_not_value_former wfΣ _ _ _ _ _ H) as hv;
          discriminate hv
        end. }
  1:{ split; [|exact IHh1].
      intros m mA s' hm. depelim hm.
      - exfalso.
        pose proof (declared_constructor_inductive' d) as dg.
        pose proof (declared_constructor_inductive' d0) as dg0.
        unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
        destruct (declared_inductive_inj dg dg0) as [_ ->].
        congruence.
      - pose proof d as dg. pose proof d0 as dg0.
        unshelve eapply declared_constructor_to_gen in dg, dg0; tea.
        destruct (declared_constructor_inj dg dg0) as [-> [-> ->]].
        destruct (IHh1 _ _ hm1) as [en es].
        split.
        + cbn [normal_form_eqb].
          rw !eqb_refl (normal_form_eqb_refl _ (normal_instance u)).
          exact (IHh2 _ hm2).
        + split; assumption.
      - exfalso.
        pose proof (declared_constructor_inductive' d) as dg.
        pose proof d0 as dg0.
        unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
        destruct (declared_inductive_inj dg dg0) as [_ ->].
        congruence.
      - exfalso.
        specialize (e0 ind u params mdecl idecl eq_refl
          (declared_constructor_inductive' d)).
        congruence. }
  1:{ split; [|exact IHh1].
      intros m mA s' hm. depelim hm.
      - exfalso. head_absurd.
      - exfalso.
        pose proof d as dg.
        pose proof (declared_constructor_inductive' d0) as dg0.
        unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
        destruct (declared_inductive_inj dg dg0) as [_ ->].
        congruence.
      - apply mkApps_notApp_inj in H as [he ha];
          [|reflexivity|reflexivity].
        noconf he. subst args0.
        (* the two derivations select the same definition of the block *)
        match goal with
        | hx : nth_error mfix idx = Some ?d |- _ =>
            rw e in hx; noconf hx
        end.
        destruct (IHh1 _ _ hm1) as [en es].
        pose proof (IHh2 _ hm2) as ends.
        destruct (IHh3 _ _ hm3) as [ens _].
        split.
        + cbn [normal_form_eqb]. rw !eqb_refl ends ens.
          reflexivity.
        + split; assumption.
      - exfalso.
        pose proof (normal_derivation_neutral_whne wfΣ hm2) as hw.
        exact (whne_not_mkApps_cofix _ _ _ _ hw). }
  1:{ split; [|exact IHh1].
      intros m mA s'' hm. depelim hm; try contradiction;
        try (pose proof (neutral_not_value_former wfΣ _ _ _ _ _ h2)
          as hv; discriminate hv).
      - exfalso.
        specialize (e ind u params mdecl idecl eq_refl
          (declared_constructor_inductive' d)).
        congruence.
      - exfalso.
        pose proof (normal_derivation_neutral_whne wfΣ h2) as hw.
        exact (whne_not_mkApps_cofix _ _ _ _ hw).
      - destruct (IHh2 _ _ _ hm2) as [en _].
        destruct (IHh1 _ _ hm1) as [eA es].
        split; [exact en|split; assumption]. }
  1:{ intros m B s' hm.
      unfold deep_neutral in hm.
      remember (nj_neutral Γ (tRel i) m B s') as j' eqn:ej' in hm.
      revert m B s' ej'.
      induction hm; intros m2 B2 sB2 ej'; noconf ej'.
      - (* both derivations read the SAME declaration out of the context *)
        match goal with
        | hx : nth_error Γ i = Some ?d |- _ => rw e in hx; noconf hx
        end.
        split; [apply normal_form_eqb_refl|apply whred_joinable_refl].
      - exfalso. head_absurd.
      - destruct (IHhm1 _ _ _ eq_refl) as [en ej].
        split; [exact en|].
        depelim hm2. exact (whred_joinable_red_r wfΣ hm2_1 ej). }
  1:{ intros m B s' hm. unfold deep_neutral in hm.
      remember (nj_neutral Γ (tConst c u) m B s') as j' eqn:ej' in hm.
      revert m B s' ej'.
      induction hm; intros m2 B2 sB2 ej'; noconf ej'.
      - pose proof d as dg. pose proof d0 as dg0.
        unshelve eapply declared_constant_to_gen in dg, dg0; tea.
        rw (declared_constant_inj _ _ dg dg0).
        split; [apply normal_form_eqb_refl|apply whred_joinable_refl].
      - exfalso. head_absurd.
      - destruct (IHhm1 _ _ _ eq_refl) as [en ej].
        split; [exact en|].
        depelim hm2. exact (whred_joinable_red_r wfΣ hm2_1 ej). }
  1:{ intros m B0 s' hm. unfold deep_neutral in hm.
      remember (nj_neutral Γ (tApp na sA sB A B f a) m B0 s')
        as j' eqn:ej' in hm.
      revert m B0 s' ej'.
      induction hm; intros m2 B2 sB2 ej'; noconf ej'.
      - destruct (IHh2 _ _ _ hm2) as [ef _].
        destruct (IHh3 _ _ hm3) as [ea _].
        destruct (IHh4 _ _ hm4) as [eb _].
        destruct (fst IHh5 _ _ _ hm5) as [earg _].
        split; [|apply whred_joinable_refl].
        cbn [normal_form_eqb].
        rw !eqb_refl !normal_sort_eqb_refl ef ea eb earg.
        reflexivity.
      - exfalso. symmetry in H. apply (f_equal head) in H.
        rw (head_tapp (mk_app_annot na sA sB A B a) f)
          head_mkApps in H.
        unfold isFixApp in e. rw H in e. discriminate e.
      - destruct (IHhm1 _ _ _ eq_refl) as [en ej].
        split; [exact en|].
        depelim hm2. exact (whred_joinable_red_r wfΣ hm2_1 ej). }
  1:{ intros m B s' hm. unfold deep_neutral in hm.
      remember (nj_neutral Γ (tProj p u params s c) m B s')
        as j' eqn:ej' in hm.
      revert m B s' ej'.
      induction hm; intros m2 B2 sB2 ej'; noconf ej'.
      - pose proof d as dg. pose proof d0 as dg0.
        unshelve eapply declared_projection_to_gen in dg, dg0; tea.
        destruct (declared_projection_inj dg dg0)
          as [<- [<- [<- <-]]].
        pose proof (IHh3 _ hm3) as eparams.
        destruct (IHh4 _ _ _ hm4) as [ec _].
        split; [|apply whred_joinable_refl].
        cbn [normal_form_eqb].
        rw !eqb_refl !normal_sort_eqb_refl
          (normal_form_eqb_refl _ (normal_instance u)) eparams ec.
        reflexivity.
      - exfalso. head_absurd.
      - destruct (IHhm1 _ _ _ eq_refl) as [en ej].
        split; [exact en|].
        depelim hm2. exact (whred_joinable_red_r wfΣ hm2_1 ej). }
  1:{ intros m B s' hm. unfold deep_neutral in hm.
      remember (nj_neutral Γ (tCase ci p c brs) m B s')
        as j' eqn:ej' in hm.
      revert m B s' ej'.
      induction hm; intros m2 B2 sB2 ej'; noconf ej'.
      - pose proof d as dg. pose proof d0 as dg0.
        unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
        destruct (declared_inductive_inj dg dg0) as [<- <-].
        pose proof (IHh2 _ hm2) as ep.
        pose proof (IHh3 _ hm3) as ecx.
        destruct (IHh4 _ _ hm4) as [er _].
        pose proof (IHh5 _ hm5) as ebs.
        destruct (IHh7 _ _ _ hm7) as [escr _].
        split; [|apply whred_joinable_refl].
        cbn [normal_form_eqb].
        rw !eqb_refl !normal_sort_eqb_refl
          (normal_form_eqb_refl _ (normal_instance (puinst p)))
          ep ecx er ebs escr.
        reflexivity.
      - exfalso.
        exact (relevance_absurd wfΣ d (ic_declared d0) e
          (ic_relevance d0)).
      - exfalso.
        pose proof d as dg. pose proof d0 as dg0.
        unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
        destruct (declared_inductive_inj dg dg0) as [_ ->].
        congruence.
      - exfalso. head_absurd.
      - destruct (IHhm1 _ _ _ eq_refl) as [en ej].
        split; [exact en|].
        depelim hm2. exact (whred_joinable_red_r wfΣ hm2_1 ej). }
  1:{ intros m B s' hm. unfold deep_neutral in hm.
      remember (nj_neutral Γ (tCase ci p c brs) m B s')
        as j' eqn:ej' in hm.
      revert m B s' ej'.
      induction hm; intros m2 B2 sB2 ej'; noconf ej'.
      - exfalso.
        exact (relevance_absurd wfΣ d0 (ic_declared d) e0
          (ic_relevance d)).
      - destruct (ic_components_unique wfΣ d d0)
          as [[[emd eid] ecd] ebr].
        rw emd eid in hm3, hm4, hm5.
        rw emd eid ecd ebr in hm6.
        rw -(ic_context_unique wfΣ d d0)
          -(ic_left_unique wfΣ d d0) in hm1.
        rw -(ic_context_unique wfΣ d d0)
          -(ic_right_unique wfΣ d d0) in hm2.
        pose proof (fst (IHh1 _ _ hm1)) as el.
        pose proof (fst (IHh2 _ _ hm2)) as er.
        pose proof (IHh3 _ hm3) as ep.
        pose proof (IHh4 _ hm4) as ecx.
        pose proof (fst (IHh5 _ _ hm5)) as eret.
        pose proof (IHh6 _ hm6) as ebs.
        pose proof (fst (fst IHh7 _ _ _ hm7)) as escr.
        rw emd eid.
        split; [|apply whred_joinable_refl].
        cbn [normal_form_eqb].
        rw !eqb_refl !normal_sort_eqb_refl
          (normal_form_eqb_refl _ (normal_instance (puinst p)))
          ep ecx eret ebs escr el er.
        reflexivity.
      - exfalso. pose proof (ic_one_branch d) as eb.
        congruence.
      - exfalso. head_absurd.
      - destruct (IHhm1 _ _ _ eq_refl) as [en ej].
        split; [exact en|].
        depelim hm2. exact (whred_joinable_red_r wfΣ hm2_1 ej). }
  1:{ intros m B s' hm. unfold deep_neutral in hm.
      remember (nj_neutral Γ (tCase ci p c []) m B s')
        as j' eqn:ej' in hm.
      revert m B s' ej'.
      induction hm; intros m2 B2 sB2 ej'; noconf ej'.
      - exfalso.
        exact (relevance_absurd wfΣ d0 d e1 e0).
      - exfalso. pose proof (ic_one_branch d0) as eb.
        congruence.
      - pose proof d as dg. pose proof d0 as dg0.
        unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
        destruct (declared_inductive_inj dg dg0) as [<- <-].
        pose proof (IHh1 _ hm1) as ep.
        pose proof (IHh2 _ hm2) as ecx.
        destruct (IHh3 _ _ hm3) as [eret _].
        destruct (fst IHh4 _ _ _ hm4) as [escr _].
        split; [|apply whred_joinable_refl].
        cbn [normal_form_eqb].
        rw !eqb_refl !normal_sort_eqb_refl
          (normal_form_eqb_refl _ (normal_instance (puinst p)))
          ep ecx eret escr.
        reflexivity.
      - exfalso. head_absurd.
      - destruct (IHhm1 _ _ _ eq_refl) as [en ej].
        split; [exact en|].
        depelim hm2. exact (whred_joinable_red_r wfΣ hm2_1 ej). }
  1:{ intros m B s' hm. unfold deep_neutral in hm.
      remember (nj_neutral Γ (mkApps (tFix mfix idx) args) m B s')
        as j' eqn:ej' in hm.
      revert m B s' ej'.
      induction hm; intros m2 B2 sB2 ej'; noconf ej';
        try (exfalso; head_absurd).
      - exfalso. apply (f_equal head) in H.
        rw (head_tapp (mk_app_annot na sA sB A0 B a1) f0)
          head_mkApps in H.
        unfold isFixApp in e0. rw H in e0. discriminate e0.
      - apply mkApps_notApp_inj in H as [he ha];
          [|reflexivity|reflexivity].
        noconf he. subst args0. rw e in e0. noconf e0.
        pose proof (IHh2 _ hm2) as eds.
        destruct (IHh3 _ _ hm3) as [ens ej].
        split; [|exact ej].
        cbn [normal_form_eqb]. rw !eqb_refl eds ens.
        reflexivity.
      - destruct (IHhm1 _ _ _ eq_refl) as [en ej].
        split; [exact en|].
        depelim hm2. exact (whred_joinable_red_r wfΣ hm2_1 ej). }
  1:{ intros m B s' hm.
      destruct (IHh1 _ _ _ hm) as [en ej].
      split; [exact en|].
      depelim h2. exact (whred_joinable_red_l wfΣ h2_1 ej). }
  (* [dn_spine_nil]: the other walk on an empty list is the same rule, so the
     two results are the incoming type itself. *)
  1:{ intros m V hm. depelim hm.
      split; [apply normal_form_eqb_refl|apply whred_joinable_refl]. }
  (* [dn_spine_cons]: the two walks consume the same annotation, since they
     consume the same list and nothing re-indexes a spine's incoming type. *)
  1:{ intros m V hm. depelim hm.
      destruct (IHh1 _ _ hm1) as [ea _].
      destruct (IHh2 _ _ hm2) as [eb _].
      destruct (fst IHh3 _ _ _ hm3) as [earg _].
      destruct (IHh4 _ _ hm4) as [es ej].
      split; [|exact ej].
      cbn [normal_form_eqb].
      rw !eqb_refl !normal_sort_eqb_refl ea eb earg es.
      reflexivity. }
  all: try solve [intros m hm; depelim hm;
    apply normal_form_eqb_refl].
  1:{ intros m hm. depelim hm.
      destruct (fst IHh2 _ _ _ hm2) as [ea _].
      pose proof (IHh3 _ hm3) as es.
      cbn [normal_form_eqb]. rw ea es. reflexivity. }
  1:{ intros m hm. depelim hm.
      exact (IHh _ hm). }
  1:{ intros m hm. depelim hm.
      pose proof (IHh1 _ hm1) as ecx.
      destruct (IHh2 _ _ hm2) as [ea _].
      cbn [normal_form_eqb].
      rw !eqb_refl !normal_sort_eqb_refl ea ecx.
      reflexivity. }
  1:{ intros m hm. depelim hm.
      pose proof (IHh1 _ hm1) as ecx.
      destruct (IHh2 _ _ hm2) as [ea _].
      destruct (fst IHh3 _ _ _ hm3) as [eb _].
      cbn [normal_form_eqb].
      rw !eqb_refl !normal_sort_eqb_refl ea eb ecx.
      reflexivity. }
  1:{ intros m hm. depelim hm.
      pose proof (IHh1 _ hm1) as ecx.
      destruct (IHh2 _ _ hm2) as [ety _].
      destruct (fst IHh3 _ _ _ hm3) as [eb _].
      pose proof (IHh4 _ hm4) as ebs.
      cbn [normal_form_eqb].
      rw ecx ety eb ebs. reflexivity. }
  1:{ intros m hm. depelim hm.
      destruct (IHh1 _ _ hm1) as [ety _].
      destruct (fst IHh2 _ _ _ hm2) as [eb _].
      pose proof (IHh3 _ hm3) as eds.
      cbn [normal_form_eqb].
      rw !eqb_refl !normal_sort_eqb_refl ety eb eds.
      reflexivity. }
Qed.

End Det.

Section DeterminismConsequences.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ).

Theorem deep_type_unique {Γ A n m s s'} :
  deep_type Σ Γ A n s -> deep_type Σ Γ A m s' ->
  normal_form_eqb Σ n m = true × normal_sort_eqb Σ s s' = true.
Proof.
  intros h h'. exact (normal_derivation_determinism wfΣ hNorm hInj _ h _ _ h').
Qed.

Theorem deep_normal_unique {Γ t n m A nA mA s s'} :
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Γ t m A mA s' ->
  normal_form_eqb Σ n m = true × normal_form_eqb Σ nA mA = true
    × normal_sort_eqb Σ s s' = true.
Proof.
  intros h h'. exact ((normal_derivation_determinism wfΣ hNorm hInj _ h).1 _ _ _ h').
Qed.

Theorem deep_whnf_nostep {Γ t u} :
  whnf Σ Γ t -> whred1 Σ Γ t u -> False.
Proof.
  intros h. exact (normal_derivation_determinism wfΣ hNorm hInj _ h u).
Qed.

End DeterminismConsequences.

Section ConversionConstructorCases.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma deep_type_sort_form {Γ s n S} :
  deep_type Σ Γ (tSort s) n S -> n = nfSort s.
Proof.
  intro h.
  destruct (deep_type_reduction_certificate Σ Γ (tSort s) n S h)
    as [B [hr hw]].
  unfold deep_red_type in hr. depelim hr.
  pose proof (red_from_sort hr1) as eB. subst B.
  unfold deep_type_whnf in hw. depelim hw; try reflexivity;
    try discriminate.
  now apply deep_whne_not_sort in hw1.
Qed.

Lemma complete_sort_case {Γ s s' n m S S'} :
  compare_sort Σ Conv s s' ->
  deep_type Σ Γ (tSort s) n S ->
  deep_type Σ Γ (tSort s') m S' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros e h h'.
  rw (deep_type_sort_form h) (deep_type_sort_form h').
  cbn [normal_form_eqb]. now apply normal_sort_eqb_spec.
Qed.

End ConversionConstructorCases.

Section ProofIrrelevanceCase.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ).

Lemma deep_normal_prop_form {Γ t n A nA s} :
  deep_normal Σ Γ t n A nA s -> Sort.is_prop s = true -> n = nfProof nA.
Proof.
  intros h hp. unfold deep_normal in h. depelim h; congruence.
Qed.

Lemma complete_proof_case {Γ t u A n m nA mA s s'} :
  Sort.is_prop s = true -> Sort.is_prop s' = true ->
  deep_normal Σ Γ t n A nA s ->
  deep_normal Σ Γ u m A mA s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros hp hp' h h'.
  rw (deep_normal_prop_form h hp) (deep_normal_prop_form h' hp').
  cbn [normal_form_eqb].
  exact (deep_type_unique wfΣ hNorm hInj
    (deep_normal_boundary Σ _ _ _ _ _ _ h)
    (deep_normal_boundary Σ _ _ _ _ _ _ h')).1.
Qed.

End ProofIrrelevanceCase.

Section ProductCase.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma deep_type_product_form {Γ na sA sB A B n S} :
  deep_type Σ Γ (tProd na sA sB A B) n S ->
  ∑ nA nB,
    n = nfProd na.(binder_relevance) sA sB nA nB ×
    deep_type Σ Γ A nA sA ×
    deep_type Σ (Γ ,, vass na sA A) B nB sB.
Proof.
  intro h.
  destruct (deep_type_reduction_certificate Σ Γ
    (tProd na sA sB A B) n S h) as [T [hr hw]].
  unfold deep_red_type in hr. depelim hr.
  pose proof (red_from_value_former Γ (tProd na sA sB A B) T
    eq_refl hr1) as eT. subst T.
  unfold deep_type_whnf in hw. depelim hw.
  - exists nA, nB. repeat split; try reflexivity; assumption.
  - exfalso. now apply deep_whne_not_product in hw1.
Qed.

End ProductCase.

Section ProductComparison.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ).

Lemma complete_product_case
    {Γ na na' sA sA' sB sB' A A' B B' n m nA mA nB mB S S'} :
  na.(binder_relevance) = na'.(binder_relevance) ->
  normal_sort_eqb Σ sA sA' = true -> normal_sort_eqb Σ sB sB' = true ->
  deep_type Σ Γ A nA sA -> deep_type Σ Γ A' mA sA' ->
  normal_form_eqb Σ nA mA = true ->
  deep_type Σ (Γ ,, vass na sA A) B nB sB ->
  deep_type Σ (Γ ,, vass na' sA' A') B' mB sB' ->
  normal_form_eqb Σ nB mB = true ->
  deep_type Σ Γ (tProd na sA sB A B) n S ->
  deep_type Σ Γ (tProd na' sA' sB' A' B') m S' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros er esA esB hA hA' eA hB hB' eB h h'.
  destruct (deep_type_product_form h) as [a [b [-> [ha hb]]]].
  destruct (deep_type_product_form h') as [a' [b' [-> [ha' hb']]]].
  pose proof (deep_type_unique wfΣ hNorm hInj ha hA).1 as ea.
  pose proof (deep_type_unique wfΣ hNorm hInj hA' ha').1 as ea'.
  pose proof (deep_type_unique wfΣ hNorm hInj hb hB).1 as eb.
  pose proof (deep_type_unique wfΣ hNorm hInj hB' hb').1 as eb'.
  cbn [normal_form_eqb].
  rw er !eqb_refl esA esB.
  rw (normal_form_eqb_trans _ _ _ _ ea
    (normal_form_eqb_trans _ _ _ _ eA ea')).
  exact (normal_form_eqb_trans _ _ _ _ eb
    (normal_form_eqb_trans _ _ _ _ eB eb')).
Qed.

End ProductComparison.

Section ComparisonStructuralRules.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ).

Definition ComparisonCompleteAt Γ t u A : Type :=
  forall n m nA mA s s',
    deep_normal Σ Γ t n A nA s ->
    deep_normal Σ Γ u m A mA s' ->
    normal_form_eqb Σ n m = true.

Lemma comparison_complete_refl Γ t A : ComparisonCompleteAt Γ t t A.
Proof.
  intros n m nA mA s s' h h'.
  exact (deep_normal_unique wfΣ hNorm hInj h h').1.
Qed.

Lemma comparison_complete_sym Γ t u A :
  ComparisonCompleteAt Γ t u A -> ComparisonCompleteAt Γ u t A.
Proof.
  intros hc n m nA mA s s' h h'.
  apply normal_form_eqb_sym. exact (hc _ _ _ _ _ _ h' h).
Qed.

Lemma comparison_complete_trans Γ t u v A :
  cumulSpec0 typing Σ Γ Conv t u A ->
  ComparisonCompleteAt Γ t u A ->
  ComparisonCompleteAt Γ u v A ->
  ComparisonCompleteAt Γ t v A.
Proof.
  intros htu hleft hright n m nA mA s s' ht hv.
  pose proof (cumul_typing wfΣ Γ Conv t u A htu).2 as hu.
  pose proof (deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ ht)) as hA.
  destruct (@deep_type_normalization_in cf Σ hNorm Γ u A s hu hA)
    as [nuA [nu hnu]].
  eapply normal_form_eqb_trans;
    [exact (hleft _ _ _ _ _ _ ht hnu)|
     exact (hright _ _ _ _ _ _ hnu hv)].
Qed.

(** Every REDUCTION rule of the conversion is settled at once.  A
    normalization of [t] begins by reducing it to weak-head normal form, and
    that reduction has to begin with the step to [u], since the step
    relation is deterministic.  So the two sides reach the same weak-head
    normal form, and the derivation for [t] can be rebuilt as one for [u]
    with the same normal form. *)
Lemma comparison_complete_step Γ t u A :
  cumulSpec0 typing Σ Γ Conv t u A ->
  whred1 Σ Γ t u -> ComparisonCompleteAt Γ t u A.
Proof.
  intros hconv hstep n m nA mA s s' ht hu.
  pose proof (hAs := deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ ht)).
  pose proof (hAs' := deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ hu)).
  pose proof (hpp := sort_is_prop_unique wfΣ hNorm hInj hAs hAs').
  destruct (Sort.is_prop s) eqn:hp.
  (* at a proposition neither side is read through its head *)
  1:{ exact (complete_proof_case wfΣ hNorm hInj hp (eq_sym hpp) ht hu). }
  unfold deep_normal in ht. depelim ht; [|cbn in hp; discriminate hp].
  rename t' into w.
  unfold deep_red_term in ht2. depelim ht2.
  (* the reduction of [t] cannot stop before the step, and its first step
     is the step, so its tail reduces [u] to the same normal form *)
  assert (hru : whred Σ Γ u w).
  { depelim ht2_1.
    - exfalso. exact (deep_whnf_nostep wfΣ hNorm hInj ht2_2 hstep).
    - assert (ev : u = u0) by (eapply weak_head_step_unique; eassumption).
      subst u0. exact ht2_1_2. }
  (* the conversion is read at the reduced type, where the two reductions
     and the step compose *)
  pose proof ht1 as ht1'. unfold deep_red_type in ht1'. depelim ht1'.
  pose proof (tcp_cons t1 c0 (tcp_refl A')) as hpath.
  pose proof (conversion_along_cumul_path Γ Conv t u A A' hpath hconv) as hconv'.
  pose proof (cumul_typing wfΣ Γ Conv t u A' hconv').2 as htu.
  pose proof (cumul_Trans typing Σ Γ Conv u t w A' (typing_closed_context t1)
    (cumul_Sym typing Σ Γ Conv t u A' hconv') c) as hcu.
  exact (deep_normal_unique wfΣ hNorm hInj
    (dn_normal_red Σ Γ u w A A' n nA s ht1
      (dn_red_term Σ Γ u w A' s t1 htu hru ht2_2 hcu) ht3 e) hu).1.
Qed.

(** The reduction rules whose weak-head step needs nothing beyond what the
    conversion rule already names.  [dn_beta] and [dn_zeta] have no premises
    at all, and the other two ask for the lookup the rule performed. *)
Lemma complete_beta_case Γ na sA sB A B na' sA' sB' A' B' b a T :
  cumulSpec0 typing Σ Γ Conv
    (tApp na sA sB A B (tLambda na' sA' sB' A' B' b) a) (b{0 := a}) T ->
  ComparisonCompleteAt Γ
    (tApp na sA sB A B (tLambda na' sA' sB' A' B' b) a) (b{0 := a}) T.
Proof.
  intro h. apply (comparison_complete_step _ _ _ _ h). constructor.
Qed.

Lemma complete_zeta_case Γ na sB b B t T U :
  cumulSpec0 typing Σ Γ Conv (tLetIn na sB b B t T) (t{0 := b}) U ->
  ComparisonCompleteAt Γ (tLetIn na sB b B t T) (t{0 := b}) U.
Proof.
  intro h. apply (comparison_complete_step _ _ _ _ h). constructor.
Qed.

Lemma complete_rel_case Γ i decl body T :
  nth_error Γ i = Some decl -> decl.(decl_body) = Some body ->
  cumulSpec0 typing Σ Γ Conv (tRel i) (lift0 (S i) body) T ->
  ComparisonCompleteAt Γ (tRel i) (lift0 (S i) body) T.
Proof.
  intros hn hb h. apply (comparison_complete_step _ _ _ _ h).
  apply dn_rel. rw hn. cbn. now rw hb.
Qed.

Lemma complete_delta_case Γ c decl body u T :
  declared_constant Σ c decl -> decl.(cst_body) = Some body ->
  cumulSpec0 typing Σ Γ Conv (tConst c u) body@[u] T ->
  ComparisonCompleteAt Γ (tConst c u) body@[u] T.
Proof.
  intros hd hb h. apply (comparison_complete_step _ _ _ _ h).
  now apply (dn_delta Σ Γ c decl body u).
Qed.

(** Three more reductions whose operational rule and conversion rule already
    ask for exactly the same premises, so the step is the rule's own data. *)
Lemma complete_fix_case Γ mfix idx args narg fn arg Targ T :
  typing Σ Γ (mkApps (tFix mfix idx) args) T ->
  unfold_fix mfix idx = Some (narg, fn) ->
  is_constructor narg (map aa_arg args) = true ->
  nth_error args narg = Some arg ->
  typing Σ Γ arg.(aa_arg) Targ -> is_relevant typing Σ Γ Targ ->
  cumulSpec0 typing Σ Γ Conv (mkApps (tFix mfix idx) args) (mkApps fn args) T ->
  ComparisonCompleteAt Γ (mkApps (tFix mfix idx) args) (mkApps fn args) T.
Proof.
  intros hT e ec en ha hr h. apply (comparison_complete_step _ _ _ _ h).
  now apply (dn_fix Σ Γ mfix idx args narg fn arg Targ T).
Qed.

Lemma complete_cofix_proj_case Γ p u pars s mfix idx args narg fn T :
  typing Σ Γ (tProj p u pars s (mkApps (tCoFix mfix idx) args)) T ->
  typing Σ Γ (tProj p u pars s (mkApps fn args)) T ->
  unfold_cofix mfix idx = Some (narg, fn) ->
  cumulSpec0 typing Σ Γ Conv (tProj p u pars s (mkApps (tCoFix mfix idx) args))
    (tProj p u pars s (mkApps fn args)) T ->
  ComparisonCompleteAt Γ (tProj p u pars s (mkApps (tCoFix mfix idx) args))
    (tProj p u pars s (mkApps fn args)) T.
Proof.
  intros h1 h2 e h. apply (comparison_complete_step _ _ _ _ h).
  now apply (dn_cofix_proj Σ Γ p u pars s mfix idx args narg fn T).
Qed.

Lemma complete_proj_case Γ p u pars s args u' arg T mdecl idecl cdecl pdecl :
  typing Σ Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) T ->
  typing Σ Γ arg T ->
  nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  ctx_inst (typing Σ) Γ args
    (List.rev (cstr_telescope p.(proj_ind) mdecl cdecl u)) ->
  cstr_node_type p.(proj_ind) mdecl cdecl u args = tInd p.(proj_ind) u pars ->
  cumulSpec0 typing Σ Γ Conv
    (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) arg T ->
  ComparisonCompleteAt Γ
    (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) arg T.
Proof.
  intros h1 h2 hn hd hc he h. apply (comparison_complete_step _ _ _ _ h).
  now apply (dn_proj Σ Γ p u pars s args u' arg T mdecl idecl cdecl pdecl).
Qed.

(** Relevant iota, now that [dn_iota] quantifies the indices the way the
    conversion rule does.  Its six premises are the six the rule carries. *)
Lemma complete_iota_rel_case Γ ci k u args p brs br mdecl idecl indices T :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  idecl.(ind_relevance) = Relevant ->
  typing Σ Γ (tConstruct ci.(ci_ind) k u args)
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
  typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) T ->
  nth_error brs k = Some br ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  cumulSpec0 typing Σ Γ Conv
    (tCase ci p (tConstruct ci.(ci_ind) k u args) brs)
    (iota_red ci.(ci_npar) p args br) T ->
  ComparisonCompleteAt Γ
    (tCase ci p (tConstruct ci.(ci_ind) k u args) brs)
    (iota_red ci.(ci_npar) p args br) T.
Proof.
  intros hd hr hc hT hb hl h. apply (comparison_complete_step _ _ _ _ h).
  now apply (dn_iota Σ Γ ci k u args p brs br mdecl idecl indices T).
Qed.

(** The record [dn_iota_irrel] asks for, assembled from the premises the
    conversion rule carries.  All but two fields are premises outright.  The
    two are the singleton conditions: an irrelevant inductive eliminating
    into every sort is a singleton proposition, which is
    [irrelevant_ind_singleton], and the branches then walk a one element
    constructor list, so there is one of them. *)
Definition irrelevant_case_data_of_rule
    {Γ ci mdecl idecl cdecl c p ps brs br s}
    (predctx := case_predicate_context ci.(ci_ind) mdecl idecl p)
    (ptm := case_motive predctx p)
    (cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl)
    (hd : declared_inductive Σ ci.(ci_ind) mdecl idecl)
    (hr : idecl.(ind_relevance) = Irrelevant)
    (hel : forall s', is_allowed_elimination idecl.(ind_kelim) s')
    (hc : typing Σ Γ c
            (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))))
    (hirr : is_irrelevant typing Σ Γ
            (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))))
    (hret : typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps))
    (hside : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
               mdecl idecl p.(pindices) predctx)
    (hbrs : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
              mdecl idecl ptm brs)
    (hres : typing Σ Γ (case_type predctx p p.(pindices) c) (tSort ps))
    (hcd : nth_error idecl.(ind_ctors) 0 = Some cdecl)
    (hbr : nth_error brs 0 = Some br)
    (hleft : typing Σ (Γ ,,, cbty.1)
               (lift0 #|cbty.1| (case_type predctx p p.(pindices) c)) (tSort s))
    (hright : typing Σ (Γ ,,, cbty.1) cbty.2 (tSort s))
  : irrelevant_case_data Σ Γ ci p c brs.
Proof.
  unshelve refine {| ic_mdecl := mdecl; ic_idecl := idecl; ic_cdecl := cdecl;
                     ic_branch := br; ic_sort := s;
                     ic_declared := hd; ic_relevance := hr;
                     ic_elimination := hel; ic_scrutinee := hc;
                     ic_irrelevant := hirr;
                     ic_left_typing := hleft; ic_right_typing := hright |}.
  - exact (@irrelevant_ind_singleton cf Σ wfΣ _ _ _ _ hd hr hel hcd).
  - (* one constructor, so one branch *)
    pose proof (@irrelevant_ind_singleton cf Σ wfΣ _ _ _ _ hd hr hel hcd)
      as hctors.
    destruct hbrs as [_ hwalk].
    apply All2i_length in hwalk. rw hctors in hwalk. cbn in hwalk.
    destruct brs as [|b0 [|b1 bs]]; cbn in hwalk, hbr;
      [discriminate hbr|now injection hbr as <-|discriminate hwalk].
  - exact (type_Case Σ Γ ci p c brs p.(pindices) ps mdecl idecl
             hd hret hc hside hbrs hres).
  - exact (typing_wf_local hleft).
Defined.

(** Irrelevant iota.  The machine reduces a case on a proposition when the
    return type and the branch type have the same normal form, and that is
    what the rule's guard, a conversion between those two types, says once
    the comparison is complete at them.  So the case is the step again, and
    the induction hypothesis the rule needs is the guard's, taken here in the
    form the type level uses, as at [complete_product_case]. *)
Lemma complete_iota_irrel_case
    {Γ ci mdecl idecl cdecl indices c p ps brs br s nl nr}
    (predctx := case_predicate_context ci.(ci_ind) mdecl idecl p)
    (ptm := case_motive predctx p)
    (cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl)
    (ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant)
    (get_proj := fun x => List.rev (make_projections ci_br x p.(pparams)
                   p.(pindices) p.(puinst) p.(pcontext)
                   (cstr_branch_context ci.(ci_ind) mdecl cdecl) cbty.1 cbty.1)) :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  idecl.(ind_relevance) = Irrelevant ->
  (forall s', is_allowed_elimination idecl.(ind_kelim) s') ->
  typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
  is_irrelevant typing Σ Γ
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
  typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
    mdecl idecl indices predctx ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
    mdecl idecl ptm brs ->
  typing Σ Γ (case_type predctx p indices c) (tSort ps) ->
  nth_error idecl.(ind_ctors) 0 = Some cdecl ->
  nth_error brs 0 = Some br ->
  (* the guard, at the comparison the induction supplies for it *)
  deep_type Σ (Γ ,,, cbty.1)
    (lift0 #|cbty.1| (case_type predctx p indices c)) nl s ->
  deep_type Σ (Γ ,,, cbty.1) cbty.2 nr s ->
  normal_form_eqb Σ nl nr = true ->
  cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) (iota_red 0 p (get_proj c) br)
    (case_type predctx p indices c) ->
  ComparisonCompleteAt Γ (tCase ci p c brs) (iota_red 0 p (get_proj c) br)
    (case_type predctx p indices c).
Proof.
  intros hd hr hel hc hirr hret hside hbrs hres hcd hbr hl hrt eg hconv.
  apply (comparison_complete_step _ _ _ _ hconv).
  (* the indices the node stores ARE the ones the scrutinee is typed at *)
  pose proof hside as hside'. destruct hside' as [_ _ _ _ _ _ _ _ _ _ eidx _].
  subst indices.
  exact (dn_iota_irrel Σ Γ ci p c brs
    (irrelevant_case_data_of_rule hd hr hel hc hirr hret hside hbrs hres
       hcd hbr (deep_type_has_type Σ _ _ _ _ hl)
       (deep_type_has_type Σ _ _ _ _ hrt))
    nl nr hl hrt eg).
Qed.

(** * A type normalized as a term is a normalized type

    Normalization is stated for a term at a sort of its type, so a TYPE is
    normalized by reading it as a term at its own sort.  What the machine
    wants of a type is [deep_type], and the two judgments agree: the weak
    head normal forms a term at a sort can take are exactly the ones a type
    takes, and at a NEUTRAL the inferred type, which need not be a sort
    outright, is re-indexed along its own reduction by [dn_neutral_red].

    This is what keeps the induction to ONE motive.  A conversion between two
    types is a conversion at a sort, so the term layer settles the type layer
    too, and the two layers do not have to be carried as a pair. *)
Lemma normal_sort_eqb_prop_l {s} :
  normal_sort_eqb Σ sProp s = true -> s = sProp.
Proof.
  rw normal_sort_eqb_spec. intro e.
  destruct s; cbn in e; [reflexivity|contradiction].
Qed.

Lemma deep_normal_whnf_sort_type {Γ t n S nS s'} :
  deep_normal_whnf Σ Γ t n (tSort S) nS s' -> deep_type_whnf Σ Γ t n S.
Proof.
  intro h. unfold deep_normal_whnf in h.
  remember (tSort S) as A eqn:eA. depelim h; try discriminate eA.
  - (* a sort *) noconf eA. eapply dn_type_sort; eassumption.
  - (* a product *) noconf eA. eapply dn_type_prod; eassumption.
  - (* an applied inductive *) noconf eA. eapply dn_type_ind; eassumption.
  - (* a neutral.  Its expected type normalizes to its own sort, so the
       recorded normal form is a sort, and then so is the normal form of the
       type the neutral was inferred at. *)
    noconf eA.
    match goal with hty : certified_derivation Σ (nj_type_whnf _ (tSort _) _ _) |- _ =>
      pose proof hty as hty'; depelim hty'
    end.
    2:{ exfalso. match goal with
        | hw : certified_derivation Σ (nj_whne _ (tSort _)) |- _ =>
            exact (deep_whne_not_sort Σ _ _ hw) end. }
    destruct nA'; cbn in e0; try discriminate e0.
    unfold deep_type in h3. depelim h3.
    depelim h3_2.
    all: try (exfalso; match goal with H : nfSort _ = _ |- _ => discriminate H end).
    2:{ exfalso.
        match goal with hn : certified_derivation Σ (nj_neutral _ _ _ _ _) |- _ =>
          pose proof (normal_derivation_neutral_nf Σ _ hn) as hnf end.
        cbn in hnf. discriminate hnf. }
    eapply dn_type_neutral.
    + exact t1.
    + exact (normal_derivation_neutral_whne wfΣ h2).
    + eapply dn_neutral_red; eassumption.
    + match goal with H : nfSort _ = nfSort _ |- _ => injection H as <- end.
      eassumption.
    + (* the sort of the sort the neutral stands at, which [dn_type_sort]
         carries for that very type *)
      eassumption.
Qed.

Lemma deep_normal_sort_type {Γ t n S nS s'} :
  deep_normal Σ Γ t n (tSort S) nS s' -> deep_type Σ Γ t n S.
Proof.
  intro h. unfold deep_normal in h.
  remember (tSort S) as A eqn:eA. depelim h.
  - (* read through the head: the reduction out of a sort is the empty one,
       so the term's own reduction is a reduction OF A TYPE at that sort *)
    subst A.
    depelim h1.
    pose proof (red_from_sort h1_1) as ->.
    depelim h2.
    eapply dn_type_red.
    + eapply dn_red_type; eassumption.
    + exact (deep_normal_whnf_sort_type h3).
  - (* a proof: its type would be a sort living in [sProp], and none does *)
    exfalso. subst A.
    unfold deep_type in h. depelim h.
    depelim h1.
    pose proof (red_from_sort h1_1) as ->.
    depelim h2.
    2:{ exact (deep_whne_not_sort Σ _ _ h2_1). }
    pose proof (normal_sort_eqb_prop_l e) as ep.
    destruct S; discriminate ep.
Qed.

(** The type layer of the comparison, which is what the machine's guards and
    the type-level congruences read.  It follows from the term layer at a
    sort by normalizing both sides there and bridging. *)
Definition TypeComparisonCompleteAt Γ A B : Type :=
  forall nA nB s s',
    deep_type Σ Γ A nA s -> deep_type Σ Γ B nB s' ->
    normal_form_eqb Σ nA nB = true.

Lemma type_comparison_complete_at {Γ A B s} :
  typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort s) ->
  ComparisonCompleteAt Γ A B (tSort s) -> TypeComparisonCompleteAt Γ A B.
Proof.
  intros hA hB hc nA nB σ σ' h h'.
  pose proof (hS := type_Sort Σ Γ s (typing_wf_local hA)
    (typing_wf_sort wfΣ hA)).
  destruct (@deep_type_normalization_in cf Σ hNorm Γ A (tSort s)
    (Sort.super s) hA hS) as [mS [m hm]].
  destruct (@deep_type_normalization_in cf Σ hNorm Γ B (tSort s)
    (Sort.super s) hB hS) as [mS' [m' hm']].
  pose proof (ea := (deep_type_unique wfΣ hNorm hInj h
    (deep_normal_sort_type hm)).1).
  pose proof (eb := (deep_type_unique wfΣ hNorm hInj
    (deep_normal_sort_type hm') h').1).
  exact (normal_form_eqb_trans _ _ _ _ ea
    (normal_form_eqb_trans _ _ _ _ (hc _ _ _ _ _ _ hm hm') eb)).
Qed.

(** And its instance at a conversion, which is the form every type-level case
    consumes: the rule's own premise supplies the two typings. *)
Lemma type_comparison_complete_of_conv {Γ A B s} :
  cumulSpec0 typing Σ Γ Conv A B (tSort s) ->
  ComparisonCompleteAt Γ A B (tSort s) -> TypeComparisonCompleteAt Γ A B.
Proof.
  intro hconv. pose proof (cumul_typing wfΣ Γ Conv A B (tSort s) hconv) as [hA hB].
  exact (type_comparison_complete_at hA hB).
Qed.

(** * The cases of the induction, in the shape the principle consumes

    [ComparisonCompleteAt] is the motive. The goal is stated at [Conv], so
    [convSpec0_ind_all] supplies exactly its recursive premises, including
    the comparison of the two types in [cumul_Cumul]. The current spec uses
    universe equality at both comparison modes. *)
Lemma rule_Trans : forall Γ t u v A,
  on_free_vars_ctx xpred0 Γ ->
  cumulSpec0 typing Σ Γ Conv t u A -> ComparisonCompleteAt Γ t u A ->
  cumulSpec0 typing Σ Γ Conv u v A -> ComparisonCompleteAt Γ u v A ->
  ComparisonCompleteAt Γ t v A.
Proof.
  intros Γ t u v A _ htu ihtu _ ihuv.
  exact (comparison_complete_trans Γ t u v A htu ihtu ihuv).
Qed.

Lemma rule_Sym : forall Γ t u A,
  cumulSpec0 typing Σ Γ Conv t u A -> ComparisonCompleteAt Γ t u A ->
  ComparisonCompleteAt Γ u t A.
Proof. intros Γ t u A _ ih. exact (comparison_complete_sym Γ t u A ih). Qed.

Lemma rule_Refl : forall Γ t A,
  typing Σ Γ t A -> ComparisonCompleteAt Γ t t A.
Proof. intros Γ t A _. exact (comparison_complete_refl Γ t A). Qed.

(** Two sorts, read as types by the bridge. *)
Lemma rule_Sort : forall Γ s s',
  All_local_env (lift_typing1 (typing Σ)) Γ -> wf_sort Σ s -> wf_sort Σ s' ->
  compare_sort Σ Conv s s' ->
  ComparisonCompleteAt Γ (tSort s) (tSort s') (tSort (Sort.super s')).
Proof.
  intros Γ s s' _ _ _ e n m nA mA σ σ' hn hm.
  exact (complete_sort_case e (deep_normal_sort_type hn)
    (deep_normal_sort_type hm)).
Qed.

(** Proof irrelevance: the type's sort is a proposition on both readings. *)
Lemma irrelevant_sort_is_prop {s : sort} :
  isSortRel s Irrelevant -> Sort.is_prop s = true.
Proof. destruct s; cbn; [reflexivity|intro e; discriminate e]. Qed.

Lemma rule_PI : forall Γ t u A,
  typing Σ Γ t A -> typing Σ Γ u A -> is_irrelevant typing Σ Γ A ->
  ComparisonCompleteAt Γ t u A.
Proof.
  intros Γ t u A ht hu [s [hs hr]] n m nA mA σ σ' hn hm.
  pose proof (hAn := deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ hn)).
  pose proof (hAm := deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ hm)).
  pose proof (ep := irrelevant_sort_is_prop hr).
  apply (complete_proof_case wfΣ hNorm hInj
    (eq_trans (sort_is_prop_unique wfΣ hNorm hInj hAn hs) ep)
    (eq_trans (sort_is_prop_unique wfΣ hNorm hInj hAm hs) ep) hn hm).
Qed.

(** The ten reductions.  Each builds its own rule to feed
    [comparison_complete_step] and then is the case lemma proved above. *)
Lemma rule_beta : forall Γ na A t a B sA sB,
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  typing Σ (Γ ,, vass na sA A) B (tSort sB) ->
  typing Σ (Γ ,, vass na sA A) t B ->
  typing Σ Γ a A ->
  ComparisonCompleteAt Γ (tApp na sA sB A B (tLambda na sA sB A B t) a)
    (t {0 := a}) (B {0 := a}).
Proof.
  intros Γ na A t a B sA sB hj hB ht ha.
  apply complete_beta_case. eapply cumul_beta; eassumption.
Qed.

Lemma rule_zeta : forall Γ na A t a B sA sB,
  lift_typing typing Σ Γ
    (Judge (Some a) A (Some sA) (Some na.(binder_relevance))) ->
  typing Σ (Γ ,, vdef na sA a A) t B ->
  typing Σ (Γ ,, vdef na sA a A) B (tSort sB) ->
  ComparisonCompleteAt Γ (tLetIn na sA a A t B) (t {0 := a}) (B {0 := a}).
Proof.
  intros Γ na A t a B sA sB hj ht hB.
  apply complete_zeta_case. eapply cumul_zeta; eassumption.
Qed.

Lemma rule_rel : forall Γ i body decl,
  All_local_env (lift_typing1 (typing Σ)) Γ ->
  nth_error Γ i = Some decl -> decl.(decl_body) = Some body ->
  ComparisonCompleteAt Γ (tRel i) (lift0 (S i) body)
    (lift0 (S i) decl.(decl_type)).
Proof.
  intros Γ i body decl hw hn hb.
  eapply complete_rel_case; [exact hn|exact hb|].
  eapply cumul_rel; eassumption.
Qed.

Lemma rule_iota_rel : forall Γ ci mdecl idecl cdecl c u args p ps brs br indices,
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let ptm := case_motive predctx p in
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  PCUICEquality.cmp_universe_instance (compare_universe Σ Conv) u p.(puinst) ->
  idecl.(ind_relevance) = Relevant ->
  typing Σ Γ (tConstruct ci.(ci_ind) c u args)
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
  is_relevant typing Σ Γ
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
  nth_error idecl.(ind_ctors) c = Some cdecl ->
  ctx_inst (typing Σ) Γ args
    (List.rev (cstr_telescope ci.(ci_ind) mdecl cdecl p.(puinst))) ->
  cstr_node_type ci.(ci_ind) mdecl cdecl p.(puinst) args
    = tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ->
  typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
  case_side_conditions
    (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p ps mdecl idecl indices predctx ->
  case_branch_typing
    (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p ps mdecl idecl ptm brs ->
  typing Σ Γ
    (case_type predctx p indices (tConstruct ci.(ci_ind) c u args)) (tSort ps) ->
  nth_error brs c = Some br ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  ComparisonCompleteAt Γ (tCase ci p (tConstruct ci.(ci_ind) c u args) brs)
    (iota_red ci.(ci_npar) p args br)
    (case_type predctx p indices (tConstruct ci.(ci_ind) c u args)).
Proof.
  intros Γ ci mdecl idecl cdecl c u args p ps brs br indices predctx ptm
    hd hui hrel hc hirr hcd hcargs hnode hret hside hbrs hres hbr hlen.
  eapply complete_iota_rel_case;
    [exact hd|exact hrel|exact hc| |exact hbr|exact hlen|].
  - exact (type_Case Σ Γ ci p (tConstruct ci.(ci_ind) c u args) brs indices ps
             mdecl idecl hd hret hc hside hbrs hres).
  - eapply cumul_iota_rel; eassumption.
Qed.

Lemma rule_iota_irrel : forall Γ ci mdecl idecl cdecl indices c p ps brs br s,
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let ptm := case_motive predctx p in
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  idecl.(ind_relevance) = Irrelevant ->
  (forall s', is_allowed_elimination idecl.(ind_kelim) s') ->
  typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
  is_irrelevant typing Σ Γ
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
  typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
  case_side_conditions
    (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p ps mdecl idecl indices predctx ->
  case_branch_typing
    (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p ps mdecl idecl ptm brs ->
  typing Σ Γ (case_type predctx p indices c) (tSort ps) ->
  nth_error (idecl.(ind_ctors)) 0 = Some cdecl ->
  nth_error brs 0 = Some br ->
  let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl in
  cumulSpec0 typing Σ (Γ ,,, cbty.1) Conv
    (lift0 #|cbty.1| (case_type predctx p indices c)) cbty.2 (tSort s) ->
  ComparisonCompleteAt (Γ ,,, cbty.1)
    (lift0 #|cbty.1| (case_type predctx p indices c)) cbty.2 (tSort s) ->
  let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant in
  let get_proj x := List.rev (make_projections ci_br x p.(pparams) p.(pindices)
                      p.(puinst) p.(pcontext)
                      (cstr_branch_context ci.(ci_ind) mdecl cdecl)
                      cbty.1 cbty.1) in
  ComparisonCompleteAt Γ (tCase ci p c brs) (iota_red 0 p (get_proj c) br)
    (case_type predctx p indices c).
Proof.
  intros Γ ci mdecl idecl cdecl indices c p ps brs br s predctx ptm
    hd hr hel hc hirr hret hside hbrs hres hcd hbr cbty hguard ihguard
    ci_br get_proj.
  (* the guard's two endpoints, normalized at the sort the rule reads them
     at and bridged to the type layer the machine's rule wants *)
  destruct (cumul_typing wfΣ (Γ ,,, cbty.1) Conv _ _ (tSort s) hguard)
    as [hL hR].
  pose proof (hS := type_Sort Σ (Γ ,,, cbty.1) s (typing_wf_local hL)
    (typing_wf_sort wfΣ hL)).
  destruct (@deep_type_normalization_in cf Σ hNorm (Γ ,,, cbty.1) _ (tSort s)
    (Sort.super s) hL hS) as [nLS [nl hnl]].
  destruct (@deep_type_normalization_in cf Σ hNorm (Γ ,,, cbty.1) _ (tSort s)
    (Sort.super s) hR hS) as [nRS [nr hnr]].
  eapply (complete_iota_irrel_case (nl := nl) (nr := nr));
    [exact hd|exact hr|exact hel|exact hc|exact hirr|exact hret|exact hside
    |exact hbrs|exact hres|exact hcd|exact hbr
    |exact (deep_normal_sort_type hnl)|exact (deep_normal_sort_type hnr)
    |exact (ihguard _ _ _ _ _ _ hnl hnr)|].
  eapply cumul_iota_irrel; eassumption.
Qed.

Lemma rule_fix : forall Γ mfix idx args narg fn arg Targ T,
  typing Σ Γ (mkApps (tFix mfix idx) args) T ->
  unfold_fix mfix idx = Some (narg, fn) ->
  is_constructor narg (map aa_arg args) = true ->
  nth_error args narg = Some arg ->
  typing Σ Γ arg.(aa_arg) Targ ->
  is_relevant typing Σ Γ Targ ->
  ComparisonCompleteAt Γ (mkApps (tFix mfix idx) args) (mkApps fn args) T.
Proof.
  intros Γ mfix idx args narg fn arg Targ T ht he hc hn ha hr.
  eapply complete_fix_case; [exact ht|exact he|exact hc|exact hn|exact ha
    |exact hr|].
  eapply cumul_fix; eassumption.
Qed.

Lemma rule_cofix_proj : forall Γ p u pars s mfix idx args narg fn T,
  typing Σ Γ (tProj p u pars s (mkApps (tCoFix mfix idx) args)) T ->
  typing Σ Γ (tProj p u pars s (mkApps fn args)) T ->
  unfold_cofix mfix idx = Some (narg, fn) ->
  ComparisonCompleteAt Γ (tProj p u pars s (mkApps (tCoFix mfix idx) args))
    (tProj p u pars s (mkApps fn args)) T.
Proof.
  intros Γ p u pars s mfix idx args narg fn T h1 h2 he.
  eapply complete_cofix_proj_case; [exact h1|exact h2|exact he|].
  eapply cumul_cofix_proj; eassumption.
Qed.

Lemma rule_delta : forall Γ c decl body (isdecl : declared_constant Σ c decl) u,
  typing Σ Γ (tConst c u) (decl.(cst_type)@[u]) ->
  decl.(cst_body) = Some body ->
  ComparisonCompleteAt Γ (tConst c u) (body@[u]) (decl.(cst_type)@[u]).
Proof.
  intros Γ c decl body isdecl u ht hb.
  eapply complete_delta_case; [exact isdecl|exact hb|].
  eapply cumul_delta; eassumption.
Qed.

Lemma rule_proj : forall Γ p u pars s mdecl idecl cdecl pdecl args u' arg T,
  typing Σ Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) T ->
  typing Σ Γ arg T ->
  nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  ctx_inst (typing Σ) Γ args
    (List.rev (cstr_telescope p.(proj_ind) mdecl cdecl u)) ->
  cstr_node_type p.(proj_ind) mdecl cdecl u args = tInd p.(proj_ind) u pars ->
  ComparisonCompleteAt Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args))
    arg T.
Proof.
  intros Γ p u pars s mdecl idecl cdecl pdecl args u' arg T h1 h2 hn hd hci he.
  eapply complete_proj_case; [exact h1|exact h2|exact hn|exact hd|exact hci
    |exact he|].
  eapply cumul_proj; eassumption.
Qed.

(** * Stability of a type's normal form under a conversion of the context

    This is the one thing the BINDING congruences need that nothing here
    supplies.  [dn_type_prod] hands over its codomain derivation in the
    context the product itself binds, so the two products of [cumul_Prod]
    hand over theirs in two DIFFERENT contexts, while the rule's induction
    hypothesis lives in the left one alone.  Normalizing the right codomain in
    the left context recovers a derivation the hypothesis can speak about, and
    what is then missing is exactly that the two normal forms of that one term
    in the two contexts agree.

    It is stated for one declaration, which is all a binder changes, and it is
    what [cumul_Lambda], [cumul_LetIn] and the two fixpoint congruences will
    ask for as well.  Neither normalization nor Property 1 supplies it here:
    moving a derivation moves the weak head steps inside it, and among those
    is [dn_iota_irrel], whose guard has to be shown to keep its verdict in the
    moved context.  The same statement was an explicit assumption of the
    development for the unannotated syntax, where the only proof of it went
    through completeness of the type comparison, which is what this induction
    is establishing. *)
(* The two declarations record sorts that the congruences now only COMPARE,
   so the move is stated at two sorts, and so is the codomain's: a binding
   congruence hands over exactly this. *)
Definition DeepTypeVassMove : Type :=
  forall Γ na na' s s' A A' B n m sB sB',
    eq_binder_annot na na' ->
    compare_sort Σ Conv s s' -> compare_sort Σ Conv sB sB' ->
    cumulSpec0 typing Σ Γ Conv A A' (tSort s) ->
    deep_type Σ (Γ ,, vass na s A) B n sB ->
    deep_type Σ (Γ ,, vass na' s' A') B m sB' ->
    normal_form_eqb Σ n m = true.

(** The move is not WEAKER than the case it serves.  Reading the two contexts
    as the domains of two PRODUCTS over one common codomain turns it into the
    comparison of those two products, whose codomain premise is reflexivity.
    With [rule_Prod] below, which goes the other way, the two are therefore
    inter-derivable: isolating the move names the content of the binding
    congruences, and lets five of them share one statement, but it does not
    reduce the problem to anything weaker than the theorem itself. *)
Lemma deep_type_vass_move_of_prod :
  (forall Γ na na' s s' sB sB' A A' B,
     TypeComparisonCompleteAt Γ (tProd na s sB A B) (tProd na' s' sB' A' B)) ->
  DeepTypeVassMove.
Proof.
  intros hprod Γ na na' s s' A A' B n m sB sB' ena es esB hconv h g.
  destruct (cumul_typing wfΣ Γ Conv A A' (tSort s) hconv) as [hA _].
  pose proof (hB := deep_type_has_type Σ _ _ _ _ h).
  pose proof (hB' := deep_type_has_type Σ _ _ _ _ g).
  (* the two declarations are well formed, which is what [type_Prod] wants *)
  pose proof (hwf := typing_wf_local hB).
  pose proof (hwf' := typing_wf_local hB').
  depelim hwf. depelim hwf'.
  pose proof (hP := type_Prod Σ Γ na A B s sB l hB).
  pose proof (hP' := type_Prod Σ Γ na' A' B s' sB' l0 hB').
  (* the right domain is typed at the sort ITS declaration records *)
  pose proof (hA' := unlift_TypUniv l0).
  pose proof (hS := type_Sort Σ Γ s (typing_wf_local hA)
    (typing_wf_sort wfΣ hA)).
  pose proof (hS' := type_Sort Σ Γ s' (typing_wf_local hA')
    (typing_wf_sort wfΣ hA')).
  destruct (@deep_type_normalization_in cf Σ hNorm Γ A (tSort s)
    (Sort.super s) hA hS) as [nAS [nA hnA]].
  destruct (@deep_type_normalization_in cf Σ hNorm Γ A' (tSort s')
    (Sort.super s') hA' hS') as [mAS [mA hmA]].
  (* each product is in weak head normal form already, so its type normal
     form is the shape rule applied to the domain and to the codomain, and
     the codomain's is the derivation the move was asked about *)
  assert (dP : deep_type Σ Γ (tProd na s sB A B)
                 (nfProd na.(binder_relevance) s sB nA n)
                 (Sort.sort_of_product s sB)).
  { eapply dn_type_red.
    - eapply dn_red_type; [exact hP|apply dn_red_refl|apply dn_whnf_prod|].
      now apply cumul_Refl.
    - eapply dn_type_prod; [exact hP|apply normal_sort_eqb_refl
        |exact (deep_normal_sort_type hnA)|exact h]. }
  assert (dP' : deep_type Σ Γ (tProd na' s' sB' A' B)
                 (nfProd na'.(binder_relevance) s' sB' mA m)
                 (Sort.sort_of_product s' sB')).
  { eapply dn_type_red.
    - eapply dn_red_type; [exact hP'|apply dn_red_refl|apply dn_whnf_prod|].
      now apply cumul_Refl.
    - eapply dn_type_prod; [exact hP'|apply normal_sort_eqb_refl
        |exact (deep_normal_sort_type hmA)|exact g]. }
  pose proof (e := hprod Γ na na' s s' sB sB' A A' B _ _ _ _ dP dP').
  cbn in e. move/andP: e => [] _ e. exact e.
Qed.

Lemma rule_Prod (hmove : DeepTypeVassMove) :
  forall Γ na na' a a' b b' s1 s1' s2 s2',
  eq_binder_annot na na' ->
  compare_sort Σ Conv s1 s1' -> wf_sort Σ s1' ->
  compare_sort Σ Conv s2 s2' -> wf_sort Σ s2' ->
  lift_typing typing Σ Γ (j_vass_s na a s1) ->
  cumulSpec0 typing Σ Γ Conv a a' (tSort s1) ->
  ComparisonCompleteAt Γ a a' (tSort s1) ->
  cumulSpec0 typing Σ (Γ ,, vass na s1 a) Conv b b' (tSort s2) ->
  ComparisonCompleteAt (Γ ,, vass na s1 a) b b' (tSort s2) ->
  ComparisonCompleteAt Γ (tProd na s1 s2 a b) (tProd na' s1' s2' a' b')
    (tSort (Sort.sort_of_product s1 s2)).
Proof.
  intros Γ na na' a a' b b' s1 s1' s2 s2' ena es1 ws1 es2 ws2 _
         hca ihca hcb ihcb n m nA mA σ σ' hn hm.
  (* the two products, read as types *)
  pose proof (ha := deep_normal_sort_type hn).
  pose proof (hb := deep_normal_sort_type hm).
  (* the two comparisons the induction supplies, at the type level *)
  pose proof (ta := type_comparison_complete_of_conv hca ihca).
  pose proof (tb := type_comparison_complete_of_conv hcb ihcb).
  destruct (deep_type_product_form ha) as [n1 [n2 [en [h1 h2]]]].
  destruct (deep_type_product_form hb) as [m1 [m2 [em [g1 g2]]]].
  (* a third derivation of the RIGHT codomain, in the LEFT context, which is
     the only context the codomain hypothesis speaks about *)
  destruct (cumul_typing wfΣ (Γ ,, vass na s1 a) Conv b b' (tSort s2) hcb)
    as [_ hb'].
  pose proof (hS := type_Sort Σ (Γ ,, vass na s1 a) s2 (typing_wf_local hb')
    (typing_wf_sort wfΣ hb')).
  destruct (@deep_type_normalization_in cf Σ hNorm (Γ ,, vass na s1 a) b'
    (tSort s2) (Sort.super s2) hb' hS) as [nb'S [m2' hm2']].
  pose proof (g2' := deep_normal_sort_type hm2').
  eapply (complete_product_case (sA := s1) (sA' := s1') (sB := s2) (sB' := s2')
            wfΣ hNorm hInj);
    [exact ena|now apply normal_sort_eqb_spec|now apply normal_sort_eqb_spec
    |exact h1|exact g1|exact (ta _ _ _ _ h1 g1)
    |exact h2|exact g2
    |exact (normal_form_eqb_trans _ _ _ _ (tb _ _ _ _ h2 g2')
              (hmove Γ na na' s1 s1' a a' b' m2' m2 s2 s2'
                     ena es1 es2 hca g2' g2))
    |exact ha|exact hb].
Qed.

(** * Reading a comparison at another type

    [cumul_Cumul] is the one case that is not a congruence: it moves a
    comparison from [A] to a convertible [B], so what it needs is that the
    normal forms the two sides have at [B] are the ones they have at [A].
    That holds as soon as a term's deep normal form does not depend on WHICH
    of two convertible types it is read at, which is the statement below.

    It is the type-change half of what the binding congruences meet as
    [DeepTypeVassMove]: there the CONTEXT a judgement is read in changes,
    here the TYPE does.  Both are stated rather than proved, for the same
    reason: a derivation at one type is rebuilt at the other by following the
    two type reductions to their weak-head forms, and at a product that walk
    goes under a binder, which is where the context change appears.  So the
    two statements meet, and neither is weaker than the congruence it
    serves. *)
Definition DeepNormalRetype : Type :=
  forall Γ t A B r n m nA nB s s',
    cumulSpec0 typing Σ Γ Conv A B (tSort r) ->
    deep_normal Σ Γ t n A nA s ->
    deep_normal Σ Γ t m B nB s' ->
    normal_form_eqb Σ n m = true.

(** The [cumul_Cumul] case.  Both sides are normalized afresh at the OLD type,
    where the rule's own induction hypothesis compares them, and each is
    carried to the new type by the statement above.  The type-level hypothesis
    the case also carries is not needed: the rule hands over the conversion
    between the two types outright, which is what the retyping reads. *)
Lemma rule_Cumul (hretype : DeepNormalRetype) :
  forall Γ t u A B s,
    cumulSpec0 typing Σ Γ Conv t u A -> ComparisonCompleteAt Γ t u A ->
    typing Σ Γ B (tSort s) ->
    cumulSpec0 typing Σ Γ Conv A B (tSort s) ->
    ComparisonCompleteAt Γ A B (tSort s) ->
    ComparisonCompleteAt Γ t u B.
Proof.
  intros Γ t u A B s hc ih hB hAB _ n m nB mB S S' ht hu.
  destruct (cumul_typing wfΣ Γ Conv t u A hc) as [htA huA].
  destruct (cumul_typing wfΣ Γ Conv A B (tSort s) hAB) as [hAs _].
  destruct (@deep_type_normalization_in cf Σ hNorm Γ t A s htA hAs)
    as [nA [n0 hn0]].
  destruct (@deep_type_normalization_in cf Σ hNorm Γ u A s huA hAs)
    as [mA [m0 hm0]].
  exact (normal_form_eqb_trans _ _ _ _
    (normal_form_eqb_sym _ _ _ (hretype Γ t A B s n0 n nA nB s S hAB hn0 ht))
    (normal_form_eqb_trans _ _ _ _ (ih _ _ _ _ _ _ hn0 hm0)
      (hretype Γ u A B s m0 m mA mB s S' hAB hm0 hu))).
Qed.

(** * The induction

    Sixteen of the twenty-eight cases are the lemmas above.  The other twelve
    are the parameters, and their statements are the ones [convSpec0_ind_all]
    prescribes, read off the application rather than restated here, so that
    what is outstanding cannot drift from what the induction needs. *)
Definition comparison_complete_all (hmove : DeepTypeVassMove)
    (hretype : DeepNormalRetype)
    Xind Xconstruct Xconst Xapp Xlambda Xletin Xcase Xproj
    Xfix Xcofix Xetafun Xetarecord :=
  convSpec0_ind_all typing Σ ComparisonCompleteAt
    rule_Trans rule_Sym rule_Refl (rule_Cumul hretype) Xind Xconstruct
    rule_Sort Xconst Xapp Xlambda (rule_Prod hmove) Xletin Xcase Xproj
    Xfix Xcofix
    rule_beta rule_zeta rule_rel rule_iota_rel rule_iota_irrel rule_fix
    rule_cofix_proj rule_delta rule_proj rule_PI
    Xetafun Xetarecord.

End ComparisonStructuralRules.

(** Function eta comparison at weak-head normal endpoints. *)
Section FunctionEtaComparison.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ).

Lemma whred_from_whnf {Γ t u} :
  whred Σ Γ t u -> whnf Σ Γ t -> u = t.
Proof.
  intros r hw. unfold whred in r. depelim r; [reflexivity|].
  exfalso. exact (deep_whnf_nostep wfΣ hNorm hInj hw r1).
Qed.

Lemma deep_normal_function_form {Γ f n na sA sB A B nP S} :
  deep_normal Σ Γ f n (tProd na sA sB A B) nP S ->
  whnf Σ Γ f -> Sort.is_prop S = false ->
  ∑ nA nB nf,
    n = nfLambda na.(binder_relevance) sA sB nA nB nf ×
    deep_type Σ Γ A nA sA ×
    deep_type Σ (Γ ,, vass na sA A) B nB sB ×
    deep_normal Σ (Γ ,, vass na sA A)
      (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 f) (tRel 0))
      nf B nB sB.
Proof.
  intros h hw hp. unfold deep_normal in h. depelim h.
  - unfold deep_red_type in h1. depelim h1.
    pose proof (red_from_value_former Γ (tProd na sA sB A B) A'
      eq_refl h1_1) as eA. subst A'.
    unfold deep_red_term in h2. depelim h2.
    pose proof (whred_from_whnf h2_1 hw) as ef. subst t'.
    depelim h3.
    + do 3 eexists. repeat split; try reflexivity; eassumption.
    + contradiction.
  - discriminate hp.
Qed.
Lemma complete_function_eta_whnf {Γ na sA sB A B f g} :
  whnf Σ Γ f -> whnf Σ Γ g ->
  @ComparisonCompleteAt cf Σ (Γ ,, vass na sA A)
    (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 f) (tRel 0))
    (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 g) (tRel 0)) B ->
  @ComparisonCompleteAt cf Σ Γ f g (tProd na sA sB A B).
Proof.
  intros hwf hwg hc n m nP mP S S' hn hm.
  pose proof (deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ hn)) as hP.
  pose proof (deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ hm)) as hP'.
  pose proof (sort_is_prop_unique wfΣ hNorm hInj hP hP') as eprop.
  destruct (Sort.is_prop S) eqn:hp.
  - exact (complete_proof_case wfΣ hNorm hInj hp (eq_sym eprop) hn hm).
  - destruct (deep_normal_function_form hn hwf hp)
      as [nA [nB [nf [-> [hA [hB hf]]]]]].
    destruct (deep_normal_function_form hm hwg (eq_sym eprop))
      as [mA [mB [ng [-> [gA [gB hg]]]]]].
    pose proof (deep_type_unique wfΣ hNorm hInj hA gA).1 as ea.
    pose proof (deep_type_unique wfΣ hNorm hInj hB gB).1 as eb.
    pose proof (hc _ _ _ _ _ _ hf hg) as ec.
    cbn [normal_form_eqb].
    rw !eqb_refl !normal_sort_eqb_refl ea eb ec. reflexivity.
Qed.
End FunctionEtaComparison.

(** Changing between expected types that reduce to sorts. *)
Section SortTypeChange.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ).

Lemma whnf_reduct_unique {Γ t u v} :
  whred Σ Γ t u -> whnf Σ Γ u ->
  whred Σ Γ t v -> whnf Σ Γ v -> u = v.
Proof.
  intros r hu r' hv.
  exact (normal_derivation_determinism wfΣ hNorm hInj _ r v
    (fun w hw => deep_whnf_nostep wfΣ hNorm hInj hu hw) r' hv).
Qed.

Lemma deep_normal_sort_reduct_type {Γ t n A nA S s} :
  whred Σ Γ A (tSort s) -> deep_normal Σ Γ t n A nA S ->
  deep_type Σ Γ t n s.
Proof.
  intros r h. unfold deep_normal in h. depelim h.
  - unfold deep_red_type in h1. depelim h1.
    pose proof (whnf_reduct_unique r (dn_whnf_sort Σ Γ s) h1_1 h1_2) as eA.
    subst A'.
    unfold deep_red_term in h2. depelim h2.
    eapply dn_type_red.
    + eapply dn_red_type; eassumption.
    + exact (deep_normal_whnf_sort_type wfΣ h3).
  - unfold deep_type in h. depelim h.
    unfold deep_red_type in h1. depelim h1.
    pose proof (whnf_reduct_unique r (dn_whnf_sort Σ Γ s) h1_1 h1_2) as eA.
    subst A'. depelim h2.
    + pose proof (normal_sort_eqb_prop_l e) as es.
      destruct s; discriminate es.
    + exfalso. exact (deep_whne_not_sort Σ _ _ h2_1).
Qed.

Lemma type_comparison_of_sort_reduct {Γ t u A s r} :
  whred Σ Γ A (tSort s) ->
  cumulSpec0 typing Σ Γ Conv t u A ->
  typing Σ Γ A (tSort r) ->
  @ComparisonCompleteAt cf Σ Γ t u A ->
  @TypeComparisonCompleteAt cf Σ Γ t u.
Proof.
  intros rA hc hA ih n m S S' ht hu.
  destruct (cumul_typing wfΣ Γ Conv t u A hc) as [htt huu].
  destruct (@deep_type_normalization_in cf Σ hNorm Γ t A r htt hA)
    as [ntA [nt hnt]].
  destruct (@deep_type_normalization_in cf Σ hNorm Γ u A r huu hA)
    as [nuA [nu hnu]].
  pose proof (deep_type_unique wfΣ hNorm hInj ht
    (deep_normal_sort_reduct_type rA hnt)).1 as et.
  pose proof (deep_type_unique wfΣ hNorm hInj
    (deep_normal_sort_reduct_type rA hnu) hu).1 as eu.
  exact (normal_form_eqb_trans _ _ _ _ et
    (normal_form_eqb_trans _ _ _ _ (ih _ _ _ _ _ _ hnt hnu) eu)).
Qed.

Lemma comparison_complete_cumul_sort_reducts {Γ t u A B sA sB r} :
  whred Σ Γ A (tSort sA) -> whred Σ Γ B (tSort sB) ->
  cumulSpec0 typing Σ Γ Conv t u A ->
  @ComparisonCompleteAt cf Σ Γ t u A ->
  cumulSpec0 typing Σ Γ Conv A B (tSort r) ->
  @ComparisonCompleteAt cf Σ Γ t u B.
Proof.
  intros rA rB hc ih hAB n m nB mB S S' ht hu.
  pose proof (cumul_typing wfΣ Γ Conv A B (tSort r) hAB).1 as hA.
  exact (type_comparison_of_sort_reduct rA hc hA ih _ _ _ _
    (deep_normal_sort_reduct_type rB ht)
    (deep_normal_sort_reduct_type rB hu)).
Qed.
Lemma sort_reduct_of_conversion {Γ A B r sB} :
  cumulSpec0 typing Σ Γ Conv A B (tSort r) ->
  whred Σ Γ B (tSort sB) -> ∑ sA, whred Σ Γ A (tSort sA).
Proof.
  intros hc rB.
  destruct (cumul_typing wfΣ Γ Conv A B (tSort r) hc) as [hA hB].
  pose proof (type_Sort Σ Γ r (typing_wf_local hA)
    (typing_wf_sort wfΣ hA)) as hR.
  destruct (@deep_type_normalization_in cf Σ hNorm Γ A (tSort r)
    (Sort.super r) hA hR) as [nAS [nA hnA]].
  destruct (@deep_type_normalization_in cf Σ hNorm Γ B (tSort r)
    (Sort.super r) hB hR) as [nBS [nB hnB]].
  destruct (deep_type_reduction_certificate Σ Γ A nA r
    (deep_normal_sort_type wfΣ hnA)) as [X [drA hwA]].
  destruct (deep_type_reduction_certificate Σ Γ B nB r
    (deep_normal_sort_type wfΣ hnB)) as [Y [drB hwB]].
  unfold deep_red_type in drA, drB. depelim drA. depelim drB.
  pose proof (whnf_reduct_unique rB (dn_whnf_sort Σ Γ sB) drB1 drB2) as eY.
  subst Y.
  assert (hBX : cumulSpec0 typing Σ Γ Conv B X (tSort r)).
  { eapply cumul_Trans; [exact (typing_closed_context hA)| |exact c].
    now apply cumul_Sym. }
  assert (hSX : cumulSpec0 typing Σ Γ Conv (tSort sB) X (tSort r)).
  { eapply cumul_Trans; [exact (typing_closed_context hA)| |exact hBX].
    now apply cumul_Sym. }
  destruct (whnf_conv_sort wfΣ hInj drA2 hSX) as [sA [eX _]].
  subst X. exists sA. exact drA1.
Qed.

Lemma comparison_complete_cumul_at_sort {Γ t u A B r sB} :
  whred Σ Γ B (tSort sB) ->
  cumulSpec0 typing Σ Γ Conv t u A ->
  @ComparisonCompleteAt cf Σ Γ t u A ->
  cumulSpec0 typing Σ Γ Conv A B (tSort r) ->
  @ComparisonCompleteAt cf Σ Γ t u B.
Proof.
  intros rB hc ih hAB.
  destruct (sort_reduct_of_conversion hAB rB) as [sA rA].
  exact (comparison_complete_cumul_sort_reducts rA rB hc ih hAB).
Qed.

End SortTypeChange.

(* ===================================================================== *)
(** * Weak-head expansion, and the two binding congruences it closes      *)
(* ===================================================================== *)

Section WeakHeadExpansion.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ).

(** A reduction of an application's head is a reduction of the application:
    [whred_trans] above composes the steps that [dn_step_app] lifts. *)
Lemma whred_app {Γ na sA sB A B f f' a} :
  whred Σ Γ f f' ->
  whred Σ Γ (tApp na sA sB A B f a) (tApp na sA sB A B f' a).
Proof.
  unfold whred. intro h. remember (nj_red Γ f f') as j eqn:ej.
  revert f f' ej. induction h; intros ff ff' ej; noconf ej.
  - apply dn_red_refl.
  - eapply dn_red_step;
      [apply dn_step_app; exact h1|exact (IHh2 _ _ eq_refl)].
Qed.

(** The two halves of a reduction to weak-head normal form. *)
Lemma deep_red_term_parts {Γ t t' A s} :
  deep_red_term Σ Γ t t' A s -> whred Σ Γ t t' * whnf Σ Γ t'.
Proof.
  intro h. unfold deep_red_term in h. depelim h. split.
  - match goal with hh : certified_derivation Σ (nj_red _ _ _) |- _ => exact hh end.
  - match goal with hh : certified_derivation Σ (nj_whnf _ _) |- _ => exact hh end.
Qed.

(** A normalization reduces to weak-head normal form first, so a derivation
    splits into that reduction and the normal form read at its reduct. *)
Lemma deep_normal_reduction_certificate {Γ t n A nA s} :
  deep_normal Σ Γ t n A nA s -> Sort.is_prop s = false ->
  ∑ A' t', (deep_red_type Σ Γ A A' s * deep_red_term Σ Γ t t' A' s)
    * deep_normal_whnf Σ Γ t' n A' nA s.
Proof.
  intros h hp. unfold deep_normal in h. depelim h; [|discriminate hp].
  exists A', t'. split; [split|]; assumption.
Qed.

(** The point of the two: a normal form read after a weak-head reduction is
    the one read before it.  Both normalizations reduce to a weak-head normal
    form, those reducts are unique, and the forms read at a common reduct
    agree. *)
Theorem deep_normal_whred_form {Γ t t' n m A nA mA s s'} :
  whred Σ Γ t t' ->
  deep_normal Σ Γ t n A nA s ->
  deep_normal Σ Γ t' m A mA s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros r h h'.
  pose proof (hA := deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ h)).
  pose proof (hA' := deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ h')).
  pose proof (eprop := sort_is_prop_unique wfΣ hNorm hInj hA hA').
  destruct (Sort.is_prop s) eqn:hp.
  - exact (complete_proof_case wfΣ hNorm hInj hp (eq_sym eprop) h h').
  - destruct (deep_normal_reduction_certificate h hp)
      as [A1 [u [[hrA hrt] hw]]].
    destruct (deep_normal_reduction_certificate h' (eq_sym eprop))
      as [A2 [v [[hrA' hrt'] hw']]].
    (* the type's weak-head reduct is the same on both sides *)
    pose proof (eA := normal_derivation_determinism wfΣ hNorm hInj _ hrA A2 s' hrA').
    subst A2.
    (* and so is the term's, since the left side reduces to the right one *)
    destruct (deep_red_term_parts hrt) as [ru hu].
    destruct (deep_red_term_parts hrt') as [rv hv].
    pose proof (euv := whnf_reduct_unique wfΣ hNorm hInj ru hu
      (whred_trans r rv) hv).
    subst v.
    exact (((normal_derivation_determinism wfΣ hNorm hInj _ hw).1 m mA s' hw').1).
Qed.

End WeakHeadExpansion.

(* ===================================================================== *)
(** * The two binding congruences the weakening closes                    *)
(* ===================================================================== *)

Section BindingCongruences.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ).

(** Substituting the variable an eta expansion introduces back into the body
    it was lifted over leaves the body alone. *)
Lemma subst_rel0_lift_id (M : term) : (lift 1 1 M) {0 := tRel 0} = M.
Proof.
  unfold subst1. change 1 with (S 0) at 2.
  rw (subst_reli_lift_id 0 0 M (le_n 0)). apply lift0_id.
Qed.

(** The eta-long body of an ABSTRACTION beta-reduces to the abstraction's own
    body: the variable the expansion introduces is substituted for the one the
    lift moved over. *)
Lemma lambda_eta_body_step {Γ na sA sB A B nb sa sb a b v} :
  whred Σ Γ (tApp na sA sB A B (lift0 1 (tLambda nb sa sb a b v)) (tRel 0)) v.
Proof.
  cbn [lift]. eapply dn_red_step; [|apply dn_red_refl].
  pose proof (h := dn_beta Σ Γ na sA sB A B nb sa sb
    (lift 1 0 a) (lift 1 1 b) (lift 1 1 v) (tRel 0)).
  rw subst_rel0_lift_id in h. exact h.
Qed.

(** An abstraction, which is weak-head normal, so its normal form is read at
    the node itself.  Both sides are normalized at the LEFT product, so the
    domain, the codomain and the eta-long body are compared in one context and
    at one type, and the eta-long body of each side reduces to its own body,
    which is what the rule's third hypothesis compares. *)
Lemma rule_Lambda :
  forall Γ na na' ty ty' codom codom' s s' s2 s2' t t',
  eq_binder_annot na na' ->
  compare_sort Σ Conv s s' -> wf_sort Σ s' ->
  compare_sort Σ Conv s2 s2' -> wf_sort Σ s2' ->
  lift_typing typing Σ Γ (j_vass_s na ty s) ->
  cumulSpec0 typing Σ Γ Conv ty ty' (tSort s) ->
  @ComparisonCompleteAt cf Σ Γ ty ty' (tSort s) ->
  cumulSpec0 typing Σ (Γ ,, vass na s ty) Conv codom codom' (tSort s2) ->
  @ComparisonCompleteAt cf Σ (Γ ,, vass na s ty) codom codom' (tSort s2) ->
  cumulSpec0 typing Σ (Γ ,, vass na s ty) Conv t t' codom ->
  @ComparisonCompleteAt cf Σ (Γ ,, vass na s ty) t t' codom ->
  @ComparisonCompleteAt cf Σ Γ (tLambda na s s2 ty codom t)
    (tLambda na' s' s2' ty' codom' t') (tProd na s s2 ty codom).
Proof.
  intros Γ na na' ty ty' codom codom' s s' s2 s2' t t'
         ena es ws es2 ws2 hj hcty ihcty hccod ihccod hct ihct
         n m nP mP S S' hn hm.
  pose proof (hP := deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ hn)).
  pose proof (hP' := deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ hm)).
  pose proof (eprop := sort_is_prop_unique wfΣ hNorm hInj hP hP').
  destruct (Sort.is_prop S) eqn:hp.
  - exact (complete_proof_case wfΣ hNorm hInj hp (eq_sym eprop) hn hm).
  - destruct (deep_normal_function_form wfΣ hNorm hInj hn
                (dn_whnf_lambda Σ Γ na s s2 ty codom t) hp)
      as [nA [nB [nf [-> [hA [hB hf]]]]]].
    destruct (deep_normal_function_form wfΣ hNorm hInj hm
                (dn_whnf_lambda Σ Γ na' s' s2' ty' codom' t') (eq_sym eprop))
      as [mA [mB [ng [-> [gA [gB hg]]]]]].
    (* the two bodies, normalized at the codomain the LEFT product carries *)
    destruct (cumul_typing wfΣ (Γ ,, vass na s ty) Conv t t' codom hct)
      as [hTt hTt'].
    destruct (cumul_typing wfΣ (Γ ,, vass na s ty) Conv codom codom'
                (tSort s2) hccod) as [hTcod _].
    destruct (@deep_type_normalization_in cf Σ hNorm (Γ ,, vass na s ty) t
                codom s2 hTt hTcod) as [nb1 [n1 hn1]].
    destruct (@deep_type_normalization_in cf Σ hNorm (Γ ,, vass na s ty) t'
                codom s2 hTt' hTcod) as [mb1 [m1 hm1]].
    pose proof (e1 := deep_normal_whred_form wfΣ hNorm hInj
      lambda_eta_body_step hf hn1).
    pose proof (e2 := deep_normal_whred_form wfΣ hNorm hInj
      lambda_eta_body_step hg hm1).
    pose proof (e3 := ihct _ _ _ _ _ _ hn1 hm1).
    pose proof (ea := (deep_type_unique wfΣ hNorm hInj hA gA).1).
    pose proof (eb := (deep_type_unique wfΣ hNorm hInj hB gB).1).
    pose proof (ec := normal_form_eqb_trans _ _ _ _ e1
      (normal_form_eqb_trans _ _ _ _ e3
        (normal_form_eqb_sym _ _ _ e2))).
    cbn [normal_form_eqb].
    rw !eqb_refl !normal_sort_eqb_refl ea eb ec. reflexivity.
Qed.

(** The eta rule.  A side is NOT assumed weak-head normal here, so each one's
    normal form is read at its weak-head reduct, and relating that to what the
    rule's hypothesis compares is exactly pushing the head's reduction under
    the binder and then under the application: [whred_lift1] and
    [whred_app]. *)
Lemma deep_normal_function_form_red {Γ f n na sA sB A B nP S} :
  deep_normal Σ Γ f n (tProd na sA sB A B) nP S ->
  Sort.is_prop S = false ->
  ∑ f' nA nB nf,
    whred Σ Γ f f' *
    (n = nfLambda na.(binder_relevance) sA sB nA nB nf) *
    deep_type Σ Γ A nA sA *
    deep_type Σ (Γ ,, vass na sA A) B nB sB *
    deep_normal Σ (Γ ,, vass na sA A)
      (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 f') (tRel 0))
      nf B nB sB.
Proof.
  intros h hp. unfold deep_normal in h. depelim h; [|discriminate hp].
  unfold deep_red_type in h1. depelim h1.
  pose proof (red_from_value_former Γ
    (tProd na sA sB A B) A' eq_refl h1_1) as eA. subst A'.
  unfold deep_red_term in h2. depelim h2.
  depelim h3.
  - exists t'. do 3 eexists.
    repeat split; try reflexivity; eassumption.
  - contradiction.
Qed.

Lemma rule_Etafun :
  forall Γ na t u A B sA sB,
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  typing Σ (Γ ,, vass na sA A) B (tSort sB) ->
  typing Σ Γ t (tProd na sA sB A B) ->
  typing Σ Γ u (tProd na sA sB A B) ->
  cumulSpec0 typing Σ (Γ ,, vass na sA A) Conv
    (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0))
    (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 u) (tRel 0)) B ->
  @ComparisonCompleteAt cf Σ (Γ ,, vass na sA A)
    (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0))
    (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 u) (tRel 0)) B ->
  @ComparisonCompleteAt cf Σ Γ t u (tProd na sA sB A B).
Proof.
  intros Γ na t u A B sA sB hj hB ht hu hcapp ihapp n m nP mP S S' hn hm.
  pose proof (hP := deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ hn)).
  pose proof (hP' := deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ hm)).
  pose proof (eprop := sort_is_prop_unique wfΣ hNorm hInj hP hP').
  destruct (Sort.is_prop S) eqn:hp.
  - exact (complete_proof_case wfΣ hNorm hInj hp (eq_sym eprop) hn hm).
  - destruct (deep_normal_function_form_red hn hp)
      as [t1 [nA [nB [nf [[[[rt ->] hA] hB1] hf]]]]].
    destruct (deep_normal_function_form_red hm (eq_sym eprop))
      as [u1 [mA [mB [ng [[[[ru ->] gA] gB] hg]]]]].
    pose proof (wfext := typing_wf_local hB).
    destruct (cumul_typing wfΣ (Γ ,, vass na sA A) Conv _ _ B hcapp)
      as [hat hau].
    destruct (@deep_type_normalization_in cf Σ hNorm (Γ ,, vass na sA A) _
                B sB hat hB) as [nB2 [n1 hn1]].
    destruct (@deep_type_normalization_in cf Σ hNorm (Γ ,, vass na sA A) _
                B sB hau hB) as [mB2 [m1 hm1]].
    pose proof (e1 := deep_normal_whred_form wfΣ hNorm hInj
      (whred_app (whred_lift1 wfext rt)) hn1 hf).
    pose proof (e2 := deep_normal_whred_form wfΣ hNorm hInj
      (whred_app (whred_lift1 wfext ru)) hm1 hg).
    pose proof (e3 := ihapp _ _ _ _ _ _ hn1 hm1).
    pose proof (ea := (deep_type_unique wfΣ hNorm hInj hA gA).1).
    pose proof (eb := (deep_type_unique wfΣ hNorm hInj hB1 gB).1).
    pose proof (ec := normal_form_eqb_trans _ _ _ _
      (normal_form_eqb_sym _ _ _ e1)
      (normal_form_eqb_trans _ _ _ _ e3 e2)).
    cbn [normal_form_eqb].
    rw !eqb_refl !normal_sort_eqb_refl ea eb ec. reflexivity.
Qed.


(* --------------------------------------------------------------------- *)
(** ** The let congruence, reduced to one fact about zeta              *)

(** A let steps by zeta, with nothing to check. *)
Lemma whred_zeta {Γ na s b B u C} :
  whred Σ Γ (tLetIn na s b B u C) (u {0 := b}).
Proof. eapply dn_red_step; [apply dn_zeta|apply dn_red_refl]. Qed.

(** So a let's own normal form is the form of its zeta reduct, read at
    whatever type the two derivations are given at.  This is the half of the
    let congruence the weak-head machinery supplies. *)
Lemma complete_letin_zeta {Γ na s b B u C T n m nC mC o o'} :
  deep_normal Σ Γ (tLetIn na s b B u C) n T nC o ->
  deep_normal Σ Γ (u {0 := b}) m T mC o' ->
  normal_form_eqb Σ n m = true.
Proof. exact (deep_normal_whred_form wfΣ hNorm hInj whred_zeta). Qed.

(** The other half, which is what [Xletin] waits on, stated at an arbitrary
    declaration because the application congruence below needs it too.
    Neither of the two things it packs is a weakening, which is why the
    renaming transport does not reach either case.  A form read under the
    declaration has to be carried out to the SUBSTITUTED body, since a let's
    own form is its zeta reduct's and an application is its head's eta
    expansion with the argument substituted; and the two sides substitute
    DIFFERENT terms, so the form has to be a congruence in what is
    substituted as well, which the comparison of those two terms is there to
    feed.  Building the first half alone would not close either case. *)
(** The left substitution must respect the declaration.  In particular a
    definition is substituted by its body, not by an unrelated term.  The
    body conversion also supplies its typing; comparison completeness alone
    can be vacuous for ill-typed bodies.  The unrestricted former statement
    is refuted by [deep_normal_subst_unrestricted_counterexample] below. *)
Definition DeepNormalSubst : Type :=
  forall Γ (dd : context_decl) A u u' x x' C,
    PCUICSubslet.subslet Σ Γ [u] [dd] ->
    cumulSpec0 typing Σ Γ Conv u u' A ->
    @ComparisonCompleteAt cf Σ Γ u u' A ->
    cumulSpec0 typing Σ (Γ ,, dd) Conv x x' C ->
    @ComparisonCompleteAt cf Σ (Γ ,, dd) x x' C ->
    @ComparisonCompleteAt cf Σ Γ (x {0 := u}) (x' {0 := u'}) (C {0 := u}).

(** The let congruence.  Each side zeta-reduces, and the reduct of each is
    normalized at the type the node's own derivation uses: the left one
    because [cumul_zeta] applies to the rule's premises outright, the right
    one because its own typing inverts to the premises [cumul_zeta] asks for
    and the two types it then carries are joined by uniqueness of typing. *)
Lemma rule_LetIn (hsubst : DeepNormalSubst) :
  forall Γ na na' t t' ty ty' codom codom' s s' s2 u u',
  eq_binder_annot na na' ->
  compare_sort Σ Conv s s' -> wf_sort Σ s' ->
  lift_typing typing Σ Γ
    (Judge (Some t) ty (Some s) (Some na.(binder_relevance))) ->
  cumulSpec0 typing Σ Γ Conv t t' ty ->
  @ComparisonCompleteAt cf Σ Γ t t' ty ->
  cumulSpec0 typing Σ Γ Conv ty ty' (tSort s) ->
  @ComparisonCompleteAt cf Σ Γ ty ty' (tSort s) ->
  cumulSpec0 typing Σ (Γ ,, vdef na s t ty) Conv codom codom' (tSort s2) ->
  @ComparisonCompleteAt cf Σ (Γ ,, vdef na s t ty) codom codom' (tSort s2) ->
  cumulSpec0 typing Σ (Γ ,, vdef na s t ty) Conv u u' codom ->
  @ComparisonCompleteAt cf Σ (Γ ,, vdef na s t ty) u u' codom ->
  @ComparisonCompleteAt cf Σ Γ (tLetIn na s t ty u codom)
    (tLetIn na' s' t' ty' u' codom') (codom {0 := t}).
Proof.
  intros Γ na na' t t' ty ty' codom codom' s s' s2 u u'
         ena es ws hj hct ihct hcty ihcty hccod ihccod hcu ihcu
         n m nP mP S S' hn hm.
  (* the type both sides are normalized at, and its sorting *)
  pose proof (hTS := deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ hn)).
  (* the LEFT reduct: [cumul_zeta] at the rule's own premises *)
  destruct (cumul_typing wfΣ (Γ ,, vdef na s t ty) Conv u u' codom hcu)
    as [hu _].
  destruct (cumul_typing wfΣ (Γ ,, vdef na s t ty) Conv codom codom'
              (tSort s2) hccod) as [hcod _].
  assert (zl : cumulSpec0 typing Σ Γ Conv (tLetIn na s t ty u codom)
                 (u {0 := t}) (codom {0 := t}))
    by (eapply cumul_zeta; eassumption).
  destruct (cumul_typing wfΣ Γ Conv _ _ _ zl) as [_ hredl].
  destruct (@deep_type_normalization_in cf Σ hNorm Γ (u {0 := t})
              (codom {0 := t}) S hredl hTS) as [mC1 [m1 hz1]].
  (* the RIGHT reduct: its own typing inverts to what [cumul_zeta] asks for *)
  pose proof (hTm := deep_normal_soundness Σ _ _ _ _ _ _ hm).
  destruct (inversion_tLetIn hTm) as [sT' [hj' [hcod' hu']]].
  assert (zr : cumulSpec0 typing Σ Γ Conv (tLetIn na' s' t' ty' u' codom')
                 (u' {0 := t'}) (codom' {0 := t'}))
    by (eapply cumul_zeta; eassumption).
  destruct (cumul_typing wfΣ Γ Conv _ _ _ zr) as [hletr hredr].
  pose proof (hredr' := typing_along_cumul_path Γ (u' {0 := t'})
    (codom' {0 := t'}) (codom {0 := t})
    (typing_unique_path wfΣ Γ (tLetIn na' s' t' ty' u' codom')
       (codom' {0 := t'}) (codom {0 := t}) hletr hTm) hredr).
  destruct (@deep_type_normalization_in cf Σ hNorm Γ (u' {0 := t'})
              (codom {0 := t}) S hredr' hTS) as [mC2 [m2 hz2]].
  (* the three comparisons *)
  pose proof (e1 := complete_letin_zeta hn hz1).
  pose proof (e2 := complete_letin_zeta hm hz2).
  assert (hsl : PCUICSubslet.subslet Σ Γ [t] [vdef na s t ty]).
  { apply PCUICSubslet.subslet_def_tip.
    exact (cumul_typing wfΣ Γ Conv t t' ty hct).1. }
  pose proof (e3 := hsubst Γ (vdef na s t ty) ty t t' u u' codom
    hsl hct ihct hcu ihcu
    _ _ _ _ _ _ hz1 hz2).
  exact (normal_form_eqb_trans _ _ _ _ e1
    (normal_form_eqb_trans _ _ _ _ e3 (normal_form_eqb_sym _ _ _ e2))).
Qed.


(* --------------------------------------------------------------------- *)
(** ** The application congruence                                        *)

(** Normalization at a product type is eta-long, so comparing two terms there
    IS comparing their eta expansions.  This reads the second off the first,
    which is the direction the application congruence needs: the expansions
    live under the binder, where the rule's own hypotheses compare the
    domain and the codomain. *)
Lemma complete_eta_bodies {Γ na sA sB A B t t'} :
  Sort.is_prop sB = false ->
  typing Σ Γ (tProd na sA sB A B) (tSort (Sort.sort_of_product sA sB)) ->
  typing Σ Γ t (tProd na sA sB A B) ->
  typing Σ Γ t' (tProd na sA sB A B) ->
  @ComparisonCompleteAt cf Σ Γ t t' (tProd na sA sB A B) ->
  @ComparisonCompleteAt cf Σ (Γ ,, vass na sA A)
    (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0))
    (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 t') (tRel 0)) B.
Proof.
  intros hp hP ht ht' ih n m nB1 mB1 o o' hn hm.
  (* the product's own sort is not [Prop], since the codomain's is not *)
  assert (hpP : Sort.is_prop (Sort.sort_of_product sA sB) = false).
  { destruct (Sort.is_prop (Sort.sort_of_product sA sB)) eqn:e => //.
    rw (is_prop_sort_prod sA sB e) in hp. discriminate hp. }
  pose proof (wfext := typing_wf_local (deep_normal_soundness Σ _ _ _ _ _ _ hn)).
  (* the two heads, normalized at the product *)
  destruct (@deep_type_normalization_in cf Σ hNorm Γ t
              (tProd na sA sB A B) (Sort.sort_of_product sA sB) ht hP)
    as [nPt [nt hnt]].
  destruct (@deep_type_normalization_in cf Σ hNorm Γ t'
              (tProd na sA sB A B) (Sort.sort_of_product sA sB) ht' hP)
    as [mPt [mt hmt]].
  destruct (deep_normal_function_form_red hnt hpP)
    as [t1 [nA [nB [nb [[[[rt ent] hA] hB] hf]]]]].
  destruct (deep_normal_function_form_red hmt hpP)
    as [t1' [mA [mB [mb [[[[rt' emt] gA] gB] hg]]]]].
  (* the comparison of the two eta-long forms gives the two bodies' *)
  pose proof (e := ih _ _ _ _ _ _ hnt hmt).
  rw ent emt in e. cbn [normal_form_eqb] in e.
  move/andP: e => [_ eb].
  (* each body is read at the head's REDUCT, so the head's reduction is
     weakened under the binder and pushed under the application *)
  pose proof (e1 := deep_normal_whred_form wfΣ hNorm hInj
    (whred_app (whred_lift1 wfext rt)) hn hf).
  pose proof (e2 := deep_normal_whred_form wfΣ hNorm hInj
    (whred_app (whred_lift1 wfext rt')) hm hg).
  exact (normal_form_eqb_trans _ _ _ _ e1
    (normal_form_eqb_trans _ _ _ _ eb (normal_form_eqb_sym _ _ _ e2))).
Qed.

(** Substituting the argument back into an eta expansion rebuilds the
    application: the domain and the head were lifted over the binder and the
    codomain over it at depth one, so each loses its lift, and the variable
    becomes the argument. *)
Lemma subst_eta_app {na sA sB A B f a} :
  (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 f) (tRel 0)) {0 := a}
  = tApp na sA sB A B f a.
Proof.
  rw /subst1 /=.
  rw (simpl_subst_k [a] A 0 1 eq_refl) (simpl_subst_k [a] B 1 1 eq_refl)
     (simpl_subst_k [a] f 0 1 eq_refl) lift0_id //.
Qed.

(** Transitivity of the comparison through a middle term that is TYPED rather
    than converted: the middle term is normalized afresh at the common type. *)
Lemma comparison_trans_of_typing {Γ x y z T} :
  typing Σ Γ y T ->
  @ComparisonCompleteAt cf Σ Γ x y T ->
  @ComparisonCompleteAt cf Σ Γ y z T ->
  @ComparisonCompleteAt cf Σ Γ x z T.
Proof.
  intros hy h1 h2 n m nT mT o o' hx hz.
  pose proof (hT := deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ hx)).
  destruct (@deep_type_normalization_in cf Σ hNorm Γ y T o hy hT)
    as [nyT [ny hny]].
  exact (normal_form_eqb_trans _ _ _ _ (h1 _ _ _ _ _ _ hx hny)
          (h2 _ _ _ _ _ _ hny hz)).
Qed.

(** The node's ANNOTATIONS are inert: an application whose head and argument
    are fixed has comparable forms under two comparable annotation sets.  This
    is the part of the application congruence that is not a congruence in the
    subterms, and it is specific to the annotated syntax, where a node carries
    its binder, its two sorts and its domain and codomain. *)
Definition DeepNormalAppAnnot : Type :=
  forall Γ na na' sA sA' sB sB' A A' B B' f a T,
    eq_binder_annot na na' ->
    compare_sort Σ Conv sA sA' -> compare_sort Σ Conv sB sB' ->
    cumulSpec0 typing Σ Γ Conv A A' (tSort sA) ->
    @ComparisonCompleteAt cf Σ Γ A A' (tSort sA) ->
    cumulSpec0 typing Σ (Γ ,, vass na sA A) Conv B B' (tSort sB) ->
    @ComparisonCompleteAt cf Σ (Γ ,, vass na sA A) B B' (tSort sB) ->
    @ComparisonCompleteAt cf Σ Γ (tApp na sA sB A B f a)
      (tApp na' sA' sB' A' B' f a) T.

Lemma eta_bodies_conversion {Γ na sA sB A B f g} :
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  typing Σ (Γ ,, vass na sA A) B (tSort sB) ->
  cumulSpec0 typing Σ Γ Conv f g (tProd na sA sB A B) ->
  cumulSpec0 typing Σ (Γ ,, vass na sA A) Conv
    (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 f) (tRel 0))
    (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 g) (tRel 0)) B.
Proof.
  intros hj hB hc.
  pose proof (wfext := typing_wf_local hB).
  pose proof (hP := type_Prod Σ Γ na A B sA sB hj hB).
  pose proof (hPl := weakening Σ Γ [vass na sA A] _ _ wfΣ wfext hP). cbn [lift] in hPl.
  destruct (inversion_tProd hPl) as [hjl hBl].
  pose proof (hf := (cumul_typing wfΣ Γ Conv f g _ hc).1).
  pose proof (hcl := nren_cumul (nren_weaken (Ξ := [vass na sA A]) wfext) hf hc).
  rw -!lift_rename in hcl. cbn [lift] in hcl.
  pose proof (hrel0 := type_Rel Σ (Γ ,, vass na sA A) 0 (vass na sA A)
    wfext eq_refl).
  assert (hcapp : cumulSpec0 typing Σ (Γ ,, vass na sA A) Conv
    (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 f) (tRel 0))
    (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 g) (tRel 0))
    ((lift 1 1 B) {0 := tRel 0})).
  { eapply cumul_App;
      [reflexivity|apply compare_sort_refl
      |exact (typing_wf_sort wfΣ (unlift_TypUniv hjl))
      |apply compare_sort_refl|exact (typing_wf_sort wfΣ hBl)
      |exact hjl| | |exact hcl|].
    - apply cumul_Refl. exact (unlift_TypUniv hjl).
    - apply cumul_Refl. exact hBl.
    - apply cumul_Refl. exact hrel0. }
  rw subst_rel0_lift_id in hcapp. exact hcapp.
Qed.

(** The application congruence.  It factors into the two:
    the subterms, through the eta expansions of the two heads and
    [DeepNormalSubst] at the binder they introduce, and then the node's own
    annotations, through [DeepNormalAppAnnot]. *)
Lemma rule_App (hsubst : DeepNormalSubst) (hannot : DeepNormalAppAnnot) :
  forall Γ na na' t t' u u' A A' B B' sA sA' sB sB',
  eq_binder_annot na na' ->
  compare_sort Σ Conv sA sA' -> wf_sort Σ sA' ->
  compare_sort Σ Conv sB sB' -> wf_sort Σ sB' ->
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  cumulSpec0 typing Σ Γ Conv A A' (tSort sA) ->
  @ComparisonCompleteAt cf Σ Γ A A' (tSort sA) ->
  cumulSpec0 typing Σ (Γ ,, vass na sA A) Conv B B' (tSort sB) ->
  @ComparisonCompleteAt cf Σ (Γ ,, vass na sA A) B B' (tSort sB) ->
  cumulSpec0 typing Σ Γ Conv t t' (tProd na sA sB A B) ->
  @ComparisonCompleteAt cf Σ Γ t t' (tProd na sA sB A B) ->
  cumulSpec0 typing Σ Γ Conv u u' A ->
  @ComparisonCompleteAt cf Σ Γ u u' A ->
  @ComparisonCompleteAt cf Σ Γ (tApp na sA sB A B t u)
    (tApp na' sA' sB' A' B' t' u') (B {0 := u}).
Proof.
  intros Γ na na' t t' u u' A A' B B' sA sA' sB sB'
         ena esA wsA' esB wsB' hj hcA ihA hcB ihB hct iht hcu ihu
         n m nP mP S S' hn hm.
  destruct (cumul_typing wfΣ Γ Conv u u' A hcu) as [hu hu'].
  destruct (cumul_typing wfΣ (Γ ,, vass na sA A) Conv B B' (tSort sB) hcB)
    as [hB _].
  destruct (cumul_typing wfΣ Γ Conv t t' (tProd na sA sB A B) hct)
    as [ht ht'].
  pose proof (hsubB := conv_subst0 hB hu hu' hcu).
  destruct (cumul_typing wfΣ Γ Conv _ _ _ hsubB) as [hBu _].
  pose proof (hTS := deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ hn)).
  pose proof (hTS' := deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ hm)).
  pose proof (eprop := sort_is_prop_unique wfΣ hNorm hInj hTS hTS').
  destruct (Sort.is_prop S) eqn:hp.
  - exact (complete_proof_case wfΣ hNorm hInj hp (eq_sym eprop) hn hm).
  - (* the codomain's sort is not [Prop] either, so the heads' forms at the
       product are the eta-long ones *)
    assert (hpB : Sort.is_prop sB = false).
    { rw (sort_is_prop_unique wfΣ hNorm hInj hBu hTS). exact hp. }
    pose proof (hP := type_Prod Σ Γ na A B sA sB hj hB).
    pose proof (heta := complete_eta_bodies hpB hP ht ht' iht).
    assert (hsl : PCUICSubslet.subslet Σ Γ [u] [vass na sA A]).
    { apply PCUICSubslet.subslet_ass_tip. exact hu. }
    pose proof (hetac := eta_bodies_conversion hj hB hct).
    pose proof (hmid := hsubst Γ (vass na sA A) A u u' _ _ B
      hsl hcu ihu hetac heta).
    rw !subst_eta_app in hmid.
    (* the middle node, typed at the type the two derivations use *)
    pose proof (hmid0 := type_App Σ Γ t' na A B sA sB u' hj hB ht' hu').
    assert (hrev : cumulSpec0 typing Σ Γ Conv (B {0 := u'}) (B {0 := u})
                     (tSort sB)) by (eapply cumul_Sym; exact hsubB).
    pose proof (hmidty := typing_along_cumul_path Γ
      (tApp na sA sB A B t' u') (B {0 := u'}) (B {0 := u})
      (tcp_cons hBu hrev (tcp_refl _)) hmid0).
    refine (comparison_trans_of_typing hmidty hmid
              (hannot Γ na na' sA sA' sB sB' A A' B B' t' u' (B {0 := u})
                 ena esA esB hcA ihA hcB ihB)
              _ _ _ _ _ _ hn hm).
Qed.

(** The induction with the cases the renaming transport closes supplied, the
    let and the application congruences reduced to [DeepNormalSubst] and, for
    the node's own annotations, [DeepNormalAppAnnot].  Eight congruences
    remain. *)
Definition comparison_complete_eight
    (hmove : @DeepTypeVassMove cf Σ) (hretype : @DeepNormalRetype cf Σ)
    (hsubst : DeepNormalSubst) (hannot : DeepNormalAppAnnot)
    Xind Xconstruct Xconst Xcase Xproj Xfix Xcofix Xetarecord :=
  comparison_complete_all wfΣ hNorm hInj hmove hretype
    Xind Xconstruct Xconst (rule_App hsubst hannot) rule_Lambda
    (rule_LetIn hsubst) Xcase Xproj Xfix Xcofix rule_Etafun Xetarecord.

End BindingCongruences.

(** Two [mapi]s over one list, related position by position, with the position
    available to the relation. *)
Lemma all2_mapi_rec_nth {X Y Z} (f : nat -> X -> Y) (g : nat -> X -> Z)
    (R : Y -> Z -> Type) (l : list X) (k : nat) :
  (forall i a, nth_error l i = Some a -> R (f (Nat.add k i) a) (g (Nat.add k i) a)) ->
  All2 R (mapi_rec f l k) (mapi_rec g l k).
Proof.
  induction l as [|a l ih] in k |- *; cbn; intro h; [constructor|].
  constructor.
  - rw -(Nat.add_0_r k). exact (h 0 a eq_refl).
  - apply ih. intros i b hb. rw Nat.add_succ_comm. exact (h (S i) b hb).
Qed.

Lemma all2_mapi_nth {X Y Z} (f : nat -> X -> Y) (g : nat -> X -> Z)
    (R : Y -> Z -> Type) (l : list X) :
  (forall i a, nth_error l i = Some a -> R (f i a) (g i a)) ->
  All2 R (mapi f l) (mapi g l).
Proof. intro h. exact (all2_mapi_rec_nth f g R l 0 h). Qed.

(* ===================================================================== *)
(** * The neutral form lemma                                             *)
(* ===================================================================== *)

(** Two CONVERTIBLE neutrals have comparable normal forms at a common type.
    [Property2], injectivity for neutrals, compares the two NEUTRAL forms;
    what this adds is that the comparison survives the two shapes where a
    neutral's normal form is NOT its neutral form, namely the two eta rules.

    The induction is on the LEFT normal derivation, and that is the design
    content: at a product the eta body's derivation is a premise of the rule
    that built the form, and at an eta-record the expansion's argument walk
    is, each position of that walk carrying the field's own type and the
    projection's own normalization.  An induction on the TYPE reaches the
    first of those but not the second, since a record's field types appear
    nowhere in its own type's derivation; the walk is where they are.  The
    motive therefore covers three judgements, [nj_normal], [nj_normal_whnf]
    and [nj_args], and the argument walk's statement compares two walks whose
    argument lists are related positionwise by [nf_arg_rel]: either the same
    term, as a record expansion's parameters are, or two convertible
    neutrals, as its projections are. *)

(** Consuming one argument of a telescope already under a substitution is the
    same as extending that substitution: the [i]-th entry's two substitutions
    compose by [subst_app_simpl]. *)
Lemma subst_telescope_cons_subst ss a Ξ :
  subst_telescope [a] 0 (subst_telescope ss 1 Ξ) = subst_telescope (a :: ss) 0 Ξ.
Proof.
  rw /subst_telescope mapi_compose. apply mapi_ext => i d.
  rw compose_map_decl. apply map_decl_ext => t.
  rw Nat.add_0_r -(subst_app_simpl [a] ss i t) //.
Qed.

(** A telescope's own well-formedness, in the order a telescope is consumed:
    each declaration's type is sorted where it stands, and the tail stands one
    binder further in.  Stating it this way rather than as [wf_local] of the
    reversed list is what keeps the walk's induction free of list surgery. *)
Inductive wf_tele {cf : checker_flags} (Σ : global_env_ext) (Γ : context)
  : context -> Type :=
| wt_nil : wf_tele Σ Γ []
| wt_ass na s A Ξ :
    typing Σ Γ A (tSort s) ->
    wf_tele Σ (Γ ,, vass na s A) Ξ ->
    wf_tele Σ Γ (vass na s A :: Ξ)
| wt_def na s b A Ξ :
    typing Σ Γ b A -> typing Σ Γ A (tSort s) ->
    wf_tele Σ (Γ ,, vdef na s b A) Ξ ->
    wf_tele Σ Γ (vdef na s b A :: Ξ).
Derive Signature for wf_tele.

(** A case node in weak-head normal form is neutral.  No value former has
    the shape of a case, so the only weak-head normal form rule that can
    conclude at one is the rule for neutrals. *)
Lemma whnf_case_whne {cf : checker_flags} {Σ : global_env_ext}
    {Γ ci p c brs} :
  whnf Σ Γ (tCase ci p c brs) -> whne Σ Γ (tCase ci p c brs).
Proof. intro h. depelim h. assumption. Qed.


(** * The case congruence

    A case node is the largest node of the syntax, and its congruence is the
    one with the most ways to go.  Everything below is organised around one
    question: what can a weak-head reduction out of a case node do?  Two
    refutations about [mkApps] come first, since the step rules that read
    their subject as an application leave their equations behind. *)

(** A fixpoint application is not a case node.  Two of the step rules read
    their subject as [mkApps (tFix _ _) args], and the equation they leave
    behind when the subject is a case has to be refuted by hand, since
    [mkApps] is a function and not a constructor. *)
Lemma mkApps_fix_not_case {mfix idx args ci p c brs} :
  tCase ci p c brs = mkApps (tFix mfix idx) args -> False.
Proof.
  destruct args as [|a l] using rev_ind; cbn; [discriminate|].
  rw mkApps_app. cbn. discriminate.
Qed.

(** Nor is a cofixpoint application a constructor, for the same reason. *)
Lemma mkApps_cofix_not_construct {mfix idx args i k u aa} :
  tConstruct i k u aa = mkApps (tCoFix mfix idx) args -> False.
Proof.
  destruct args as [|a l] using rev_ind; cbn; [discriminate|].
  rw mkApps_app. cbn. discriminate.
Qed.

Section NeutralForm.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ) (hne : Property2 Σ).

(** Weakening by one declaration, with the length already computed. *)
Lemma weaken1 {Γ dd t T} :
  wf_local Σ (Γ ,, dd) -> typing Σ Γ t T ->
  typing Σ (Γ ,, dd) (lift0 1 t) (lift0 1 T).
Proof. intros hw ht. exact (weakening Σ Γ [dd] t T wfΣ hw ht). Qed.

Lemma nren_weaken1 {Γ dd} :
  wf_local Σ (Γ ,, dd) -> nren (Σ := Σ) Γ (Γ ,, dd) (lift_renaming 1 0).
Proof. intro hw. exact (nren_weaken (Ξ := [dd]) hw). Qed.

(** Looking a spine's structural position up after one more argument. *)
Lemma nth_error_snoc_eq {X} (l : list X) (x : X) :
  nth_error (l ++ [x]) #|l| = Some x.
Proof. induction l as [|y l ih]; cbn; [reflexivity|exact ih]. Qed.

Lemma nth_error_snoc_lt {X} (l : list X) (x : X) n :
  n < #|l| -> nth_error (l ++ [x]) n = nth_error l n.
Proof.
  induction l as [|y l ih] in n |- *; cbn; [lia|].
  destruct n as [|n]; [reflexivity|]. intro hn. apply ih. lia.
Qed.

Lemma nth_error_snoc_gt {X} (l : list X) (x : X) n :
  #|l| < n -> nth_error (l ++ [x]) n = None.
Proof.
  induction l as [|y l ih] in n |- *; cbn.
  - destruct n as [|[|n]]; cbn; [lia|reflexivity|reflexivity].
  - destruct n as [|n]; [lia|]. intro hn. apply ih. lia.
Qed.

(** Applying a spine's head once more appends one annotation to the spine. *)
Lemma mkApps_snoc_app {na sA sB A B f args a} :
  tApp na sA sB A B (mkApps f args) a
  = mkApps f (args ++ [mk_app_annot na sA sB A B a]).
Proof. rw mkApps_app //. Qed.

(** A neutral applied to a neutral argument is neutral.  The only rule that
    cares which neutral the head is, is the fixpoint's: an application may
    reach the structural position, and then the new argument is the one that
    has to be stuck, which is exactly the hypothesis.  The typing premise is
    there for [dn_whne_fix_undef], whose head is a fixpoint with no such
    definition and so is not typable. *)
Lemma whne_app_aux {j} (h : certified_derivation Σ j) :
  match j return Type with
  | nj_whne Γ f =>
      forall na sA sB A B a T,
        typing Σ Γ f T -> whne Σ Γ a ->
        whne Σ Γ (tApp na sA sB A B f a)
  | _ => unit
  end.
Proof.
  induction h; cbn; try exact tt.
  (* dn_whne_rel *)
  - intros na sA sB A B a T ht ha. apply dn_whne_app; [|reflexivity].
    now apply dn_whne_rel.
  (* dn_whne_const *)
  - intros na sA sB A B a T ht ha. apply dn_whne_app; [|reflexivity].
    eapply dn_whne_const; eassumption.
  (* dn_whne_app *)
  - intros na0 sA0 sB0 A0 B0 a0 T0 ht ha. apply dn_whne_app.
    + eapply dn_whne_app; eassumption.
    + rw /isFixApp (head_tapp (mk_app_annot na sA sB A B a) f). exact e.
  (* dn_whne_case *)
  - intros na sA sB A B a0 T0 ht ha. apply dn_whne_app; [|reflexivity].
    eapply dn_whne_case; eassumption.
  (* dn_whne_case_irrel *)
  - intros na sA sB A B a T ht ha. apply dn_whne_app; [|reflexivity].
    eapply dn_whne_case_irrel; eassumption.
  (* dn_whne_case_empty *)
  - intros na sA sB A B a T ht ha. apply dn_whne_app; [|reflexivity].
    eapply dn_whne_case_empty; eassumption.
  (* dn_whne_proj *)
  - intros na sA sB A B a T ht ha. apply dn_whne_app; [|reflexivity].
    now apply dn_whne_proj.
  (* dn_whne_fix_undef: not typable *)
  - intros na sA sB A B a T ht ha.
    destruct (inversion_tFix ht) as [decl [_ [_ [hnth _]]]].
    exfalso. move: e. rw /unfold_fix hnth //.
  (* dn_whne_fix_short: the new argument may be the structural one *)
  - intros na0 sA0 sB0 A0 B0 a0 T0 ht ha.
    rw mkApps_snoc_app.
    pose proof (hl := e0). apply nth_error_None in hl. rw length_map in hl.
    destruct (Nat.eq_dec narg #|args|) as [->|hdiff].
    + eapply dn_whne_fix_stuck; [exact e| |exact ha].
      rw map_app /= -(length_map aa_arg args) nth_error_snoc_eq //.
    + eapply dn_whne_fix_short; [exact e|].
      rw map_app /= nth_error_snoc_gt //. rw length_map. lia.
  (* dn_whne_fix_stuck *)
  - intros na0 sA0 sB0 A0 B0 a1 T0 ht ha.
    rw mkApps_snoc_app.
    eapply dn_whne_fix_stuck; [exact e| |exact h].
    pose proof (hl := nth_error_Some_length e0). rw length_map in hl.
    rw map_app /= nth_error_snoc_lt; [rw length_map; lia|exact e0].
  (* dn_whne_fix_irrel *)
  - intros na0 sA0 sB0 A0 B0 a1 T0 ht ha.
    rw mkApps_snoc_app.
    eapply dn_whne_fix_irrel; [exact e| |exact t|exact i].
    rw nth_error_snoc_lt; [exact (nth_error_Some_length e0)|exact e0].
Qed.

Lemma whne_app_of_whne {Γ na sA sB A B f a T} :
  typing Σ Γ f T -> whne Σ Γ f -> whne Σ Γ a ->
  whne Σ Γ (tApp na sA sB A B f a).
Proof. intros ht hf ha. exact (whne_app_aux hf na sA sB A B a T ht ha). Qed.

(** At a weak-head normal type that is neither a product nor an eta-record,
    a neutral's normal form IS its neutral form: the eta rules are exactly the
    two the side conditions rule out, and every other rule builds a value. *)
Lemma normal_whnf_of_whne {Γ x n A nA s} :
  whne Σ Γ x ->
  (match A with tProd _ _ _ _ _ => False | _ => True end) ->
  (forall i u args md id, A = tInd i u args ->
     declared_inductive Σ i md id -> eta_record id = false) ->
  deep_normal_whnf Σ Γ x n A nA s ->
  ∑ A' s', deep_neutral Σ Γ x n A' s'.
Proof.
  intros hx hprod heta h. unfold deep_normal_whnf in h. depelim h.
  - exfalso. now eapply deep_whne_not_sort.
  - exfalso. now eapply deep_whne_not_product.
  - contradiction.
  - exfalso. now eapply deep_whne_not_ind.
  - exfalso. pose proof (hv := whne_not_value_former _ _ hx). discriminate hv.
  - exfalso. pose proof (he := heta _ _ _ _ _ eq_refl (proj1 d)).
    congruence.
  - exfalso. now eapply whne_not_mkApps_cofix.
  - exists A', s'. assumption.
Qed.

(** The base shape: both normal forms are the two neutral forms, and
    [Property2] compares those. *)
Lemma neutral_form_base {Γ x y T n m A nA' mA' s0 s1} :
  whne Σ Γ x -> whne Σ Γ y ->
  cumulSpec0 typing Σ Γ Conv x y T ->
  (match A with tProd _ _ _ _ _ => False | _ => True end) ->
  (forall i u args md id, A = tInd i u args ->
     declared_inductive Σ i md id -> eta_record id = false) ->
  deep_normal_whnf Σ Γ x n A nA' s0 ->
  deep_normal_whnf Σ Γ y m A mA' s1 ->
  normal_form_eqb Σ n m = true.
Proof.
  intros hx hy hc hprod heta hn hm.
  destruct (normal_whnf_of_whne hx hprod heta hn) as [Ax [sx hnx]].
  destruct (normal_whnf_of_whne hy hprod heta hm) as [Ay [sy hny]].
  exact (hne Γ x y T n m Ax Ay sx sy hx hy hc hnx hny).
Qed.

(** At a product type a neutral's weak-head normal form is the eta-long one:
    the only other rule, [dn_normal_neutral], rules a product out. *)
Lemma normal_whnf_fun_form {Γ f n na sA sB A B nP S} :
  whne Σ Γ f ->
  deep_normal_whnf Σ Γ f n (tProd na sA sB A B) nP S ->
  ∑ nA nB nf,
    (n = nfLambda na.(binder_relevance) sA sB nA nB nf) *
    deep_type Σ Γ A nA sA *
    deep_type Σ (Γ ,, vass na sA A) B nB sB *
    deep_normal Σ (Γ ,, vass na sA A)
      (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 f) (tRel 0)) nf B nB sB.
Proof.
  intros hf h. unfold deep_normal_whnf in h. depelim h.
  - do 3 eexists. repeat split; try reflexivity; eassumption.
  - contradiction.
Qed.

(** One inductive cannot be an eta-record and not be one.  Three of the
    weak-head normal form rules carry that it is not, so ruling them out at a
    record is this clash. *)
Lemma declared_inductive_eta_clash_true {ind md id md' id'} :
  declared_inductive Σ ind md id -> declared_inductive Σ ind md' id' ->
  eta_record id = true -> eta_record id' = false -> False.
Proof.
  intros h1 h2 e1 e2.
  unshelve eapply declared_inductive_to_gen in h1, h2; tea.
  destruct (declared_inductive_inj h1 h2) as [emd eid]. congruence.
Qed.

(** At an eta-record type a neutral's weak-head normal form is the record's
    constructor applied to the parameters and to the neutral's projections. *)
Lemma normal_whnf_record_form {Γ x n i u params nI s md id} :
  declared_inductive Σ i md id -> eta_record id = true ->
  deep_normal_whnf Σ Γ x n (tInd i u params) nI s ->
  ∑ cd nargs,
    (nth_error id.(ind_ctors) 0 = Some cd) *
    (n = nfConstruct i 0 (normal_instance u) nargs) *
    deep_args Σ Γ (params ++ record_projections i md id u params x)
      (List.rev (cstr_telescope i md cd u)) nargs.
Proof.
  intros hd hrec h. unfold deep_normal_whnf in h. depelim h.
  (* a constructor, a cofixpoint application and a neutral all carry that the
     inductive is NOT an eta-record, each in its own way *)
  - exfalso.
    eapply declared_inductive_eta_clash_true; [exact hd| |exact hrec|eassumption].
    exact (proj1 d).
  - (* the real case *)
    pose proof (hd1 := proj1 d). pose proof (hd2 := hd).
    unshelve eapply declared_inductive_to_gen in hd1, hd2; tea.
    destruct (declared_inductive_inj hd1 hd2) as [emd eid].
    subst mdecl idecl.
    exists cdecl, nargs.
    split; [split; [exact (proj2 d)|reflexivity]|assumption].
  - exfalso.
    eapply declared_inductive_eta_clash_true; [exact hd| |exact hrec|eassumption].
    eassumption.
  - exfalso.
    match goal with
    | hcond : forall _ _ _ _ _, _ = tInd _ _ _ -> _ |- _ =>
        pose proof (he := hcond _ _ _ _ _ eq_refl hd)
    end.
    congruence.
Qed.

(** Nothing below is a parameter any more.  The two obligations the eta-record
    case used to carry are discharged here.

    [record_projections_conv] is [cumul_Proj] at each position of a record's
    expansion, and what that rule asks for about the block is what the
    record's declaration and the scrutinee's own type supply.

    [args_subst_move] moves a walk between two instantiations of one telescope
    by convertible substitutions, which is what the two walks of a congruence
    need: they consume comparable but DIFFERENT arguments, so each one's tail
    telescope is a different instantiation of the same thing.  It is
    [DeepNormalRetype] one level up, at a walk rather than at a term, and
    [DeepNormalRetype] is all it costs: nothing is transported, each position
    being normalized afresh at the new field type. *)

Definition nf_arg_rel (Γ : context) (a b : term) : Type :=
  (a = b) + ((whne Σ Γ a * whne Σ Γ b) *
             ∑ Ta, cumulSpec0 typing Σ Γ Conv a b Ta).


(** A telescope's well-formedness, read off the [wf_local] of the context it
    reverses to.  This is the one place the list surgery happens. *)
Lemma wf_tele_of_wf_local (Ξ : context) :
  forall Γ, wf_local Σ (Γ ,,, List.rev Ξ) -> wf_tele Σ Γ Ξ.
Proof.
  induction Ξ as [|d Ξ ih]; intros Γ hw; [constructor|].
  cbn [List.rev] in hw. rw /app_context -app_assoc in hw.
  pose proof (hwd := (All_local_env_app_inv hw).1).
  pose proof (hj := (All_local_env_tip hwd).2).
  destruct d as [na [b|] A sd].
  - exact (wt_def Σ Γ na sd b A Ξ (fst hj) (unlift_TypUniv hj) (ih _ hw)).
  - exact (wt_ass Σ Γ na sd A Ξ (unlift_TypUniv hj) (ih _ hw)).
Qed.

Corollary wf_tele_cstr {Γ ind md id cd u k} :
  wf_local Σ Γ -> declared_constructor Σ (ind, k) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  wf_tele Σ Γ (List.rev (cstr_telescope ind md cd u)).
Proof.
  intros hw hd hu. apply wf_tele_of_wf_local. rw List.rev_involutive.
  exact (conv_boundary_cstr_telescope hw hd hu).
Qed.

(** A walk moves between two instantiations of one telescope by convertible
    substitutions.  Nothing is transported: each position is normalized afresh
    at the new field type, and [DeepNormalRetype] says that the form it gets
    there is the form it had at the old one.  This is what the two walks of a
    congruence need, since they consume comparable but DIFFERENT arguments and
    so arrive at two different instantiations of the same telescope. *)
Lemma args_subst_move (hretype : @DeepNormalRetype cf Σ)
    (Γ : context) (Ξ : context) :
  forall Δ ss ss' args n,
    wf_local Σ Γ ->
    conv_subslet (Σ := Σ) Γ ss ss' Δ ->
    wf_tele Σ (Γ ,,, Δ) Ξ ->
    deep_args Σ Γ args (subst_telescope ss' 0 Ξ) n ->
    ∑ n', deep_args Σ Γ args (subst_telescope ss 0 Ξ) n' *
            (normal_form_eqb Σ n n' = true).
Proof.
  induction Ξ as [|d Ξ ih]; intros Δ ss ss' args n hwG hss hwt hw.
  - rw /subst_telescope /= in hw |- *. depelim hw.
    exists nfNil. split; [constructor|reflexivity].
  - depelim hwt.
    + (* an assumption: the walk consumes an argument *)
      rw (subst_telescope_cons ss' 0 (vass na s A) Ξ) in hw.
      cbn [map_decl decl_name decl_sort decl_body decl_type] in hw.
      depelim hw.
      rw (subst_telescope_cons_subst ss' a Ξ) in hw3.
      pose proof (hconv := typing_subst_congr_list hwG hss t).
      pose proof (hA := (cumul_typing wfΣ Γ Conv _ _ _ hconv).1).
      assert (hrev : cumulSpec0 typing Σ Γ Conv (subst0 ss' A) (subst0 ss A)
        (tSort s)) by (eapply cumul_Sym; exact hconv).
      pose proof (hargT := normal_derivation_typing Σ _ hw2).
      pose proof (hargT' := type_Cumul Σ Γ _ _ _ s hargT hA hrev).
      destruct (@deep_type_normalization_in cf Σ hNorm Γ a (subst0 ss A) s
                  hargT' hA) as [nA1 [n1 hn1]].
      pose proof (eargs := hretype Γ a (subst0 ss' A) (subst0 ss A) s
        _ _ _ _ _ _ hrev hw2 hn1).
      assert (hss2 : conv_subslet (Σ := Σ) Γ (a :: ss) (a :: ss')
                       (Δ ,, vass na s A)).
      { eapply conv_subslet_ass; [exact hss|exact hargT'|exact hargT|].
        apply cumul_Refl. exact hargT'. }
      destruct (ih (Δ ,, vass na s A) (a :: ss) (a :: ss') args0 nargs
                  hwG hss2 hwt hw3) as [n2 [hw4 e2]].
      exists (nfCons n1 n2).
      rw (subst_telescope_cons ss 0 (vass na s A) Ξ).
      cbn [map_decl decl_name decl_sort decl_body decl_type].
      split.
      * eapply dn_args_ass;
          [exact (deep_normal_boundary Σ _ _ _ _ _ _ hn1)|exact hn1|].
        rw (subst_telescope_cons_subst ss a Ξ). exact hw4.
      * cbn [normal_form_eqb]. rw eargs e2 //.
    + (* a let: the walk skips it, and the substitution grows by its body *)
      rw (subst_telescope_cons ss' 0 (vdef na s b A) Ξ) in hw.
      cbn [map_decl decl_name decl_sort decl_body decl_type] in hw.
      depelim hw.
      rw (subst_telescope_cons_subst ss' (subst0 ss' b) Ξ) in hw.
      pose proof (hconvA := typing_subst_congr_list hwG hss t0).
      pose proof (hconvb := typing_subst_congr_list hwG hss t).
      pose proof (hA := (cumul_typing wfΣ Γ Conv _ _ _ hconvA).1).
      pose proof (hbl := (cumul_typing wfΣ Γ Conv _ _ _ hconvb).1).
      pose proof (hbr := (cumul_typing wfΣ Γ Conv _ _ _ hconvb).2).
      pose proof (hA' := (cumul_typing wfΣ Γ Conv _ _ _ hconvA).2).
      assert (hss2 : conv_subslet (Σ := Σ) Γ
                       (subst0 ss b :: ss) (subst0 ss' b :: ss')
                       (Δ ,, vdef na s b A)).
      { eapply conv_subslet_def; [exact hss|exact hbl| |exact hconvb].
        exact (type_Cumul Σ Γ _ _ _ s hbr hA' hconvA). }
      destruct (ih (Δ ,, vdef na s b A) (subst0 ss b :: ss)
                  (subst0 ss' b :: ss') args n hwG hss2 hwt hw)
        as [n2 [hw3 e2]].
      exists n2.
      rw (subst_telescope_cons ss 0 (vdef na s b A) Ξ).
      cbn [map_decl decl_name decl_sort decl_body decl_type].
      split; [|exact e2].
      eapply dn_args_def.
      rw (subst_telescope_cons_subst ss (subst0 ss b) Ξ). exact hw3.
Qed.

(** A record has no indices, so the arguments of its type are its parameters
    alone. *)
Lemma eta_record_no_indices {id} : eta_record id = true -> id.(ind_indices) = [].
Proof.
  rw /eta_record. destruct (ind_ctors id) as [|cd0 [|??]] => //.
  destruct (ind_indices id) => //.
Qed.

(** One projection of two convertible scrutinees.  This is [cumul_Proj], and
    what the rule asks for about the block is what the record's declaration
    and the scrutinee's own type supply. *)
Lemma record_projection_conv {Γ x y ind md id cd u params pd k} :
  declared_constructor Σ (ind, 0) md id cd ->
  nth_error id.(ind_projs) k = Some pd ->
  #|params| = md.(ind_npars) ->
  ctx_inst (typing Σ) Γ params
    (List.rev (subst_instance u md.(ind_params))) ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  typing Σ Γ x (tInd ind u params) ->
  cumulSpec0 typing Σ Γ Conv x y (tInd ind u params) ->
  cumulSpec0 typing Σ Γ Conv
    (tProj (mkProjection ind md.(ind_npars) k) u params
       (subst_instance_sort u pd.(proj_sort)) x)
    (tProj (mkProjection ind md.(ind_npars) k) u params
       (subst_instance_sort u pd.(proj_sort)) y)
    (subst0 (x :: List.rev params) pd.(proj_type)@[u]).
Proof.
  intros hd hk hlen hip hu hx hcc.
  assert (hd0 : declared_projection Σ
    (mkProjection ind md.(ind_npars) k) md id cd pd)
    by exact (conj hd (conj hk eq_refl)).
  eapply cumul_Proj;
    [exact hd0|apply compare_sort_refl| | |exact hu|exact hu|exact hlen| |
     exact (cumul_ctx_inst_refl hip)|exact hcc|reflexivity].
  - exact (typing_wf_sort wfΣ (PCUICAnnotatedProjection.declared_projection_sorting hd0 hx hlen hip)).
  - apply cmp_universe_instance_refl. intro z. reflexivity.
  - exact (PCUICAnnotatedProjection.declared_projection_sorting hd0 hx hlen hip).
Qed.

(** All the projections at once, which is what the eta-record case of the
    neutral form lemma asks for. *)
Lemma record_projections_conv {Γ x y ind md id cd u params sr T} :
  declared_constructor Σ (ind, 0) md id cd ->
  eta_record id = true ->
  typing Σ Γ (tInd ind u params) (tSort sr) ->
  whne Σ Γ x -> whne Σ Γ y ->
  typing Σ Γ x (tInd ind u params) ->
  typing Σ Γ y (tInd ind u params) ->
  cumulSpec0 typing Σ Γ Conv x y T ->
  All2 (nf_arg_rel Γ)
    (record_projections ind md id u params x)
    (record_projections ind md id u params y).
Proof.
  intros hd hrec hPs hwx hwy hx hy hc.
  destruct (inversion_tInd hPs) as [md' [id' [hwf [hdi [hu hip]]]]].
  pose proof (hd1 := proj1 hd). pose proof (hd2 := hdi).
  unshelve eapply declared_inductive_to_gen in hd1, hd2; tea.
  destruct (declared_inductive_inj hd1 hd2) as [emd eid]. subst md' id'.
  rw /ind_telescope (eta_record_no_indices hrec) in hip.
  pose proof (hlen0 := ctx_inst_length hip).
  rw context_assumptions_rev context_assumptions_subst_instance in hlen0.
  pose proof (hnp := declared_minductive_ind_npars (proj1 hdi)).
  assert (hlen : #|params| = md.(ind_npars)) by (rw hlen0 hnp //).
  pose proof (hcc := conversion_along_cumul_path Γ Conv x y T
    (tInd ind u params)
    (typing_unique_path wfΣ Γ x T (tInd ind u params)
       (cumul_typing wfΣ Γ Conv x y T hc).1 hx) hc).
  rw /record_projections. apply all2_mapi_nth.
  intros i pd hpd. right. split.
  - split; [now apply dn_whne_proj|now apply dn_whne_proj].
  - exists (subst0 (x :: List.rev params) pd.(proj_type)@[u]).
    exact (record_projection_conv hd hpd hlen hip hu hx hcc).
Qed.

Definition neutral_form_prop (j : normalization_judgment) : Type :=
  match j return Type with
  | nj_normal Γ x n A nA s =>
      forall y m mA s' T,
        whne Σ Γ x -> whne Σ Γ y ->
        cumulSpec0 typing Σ Γ Conv x y T ->
        deep_normal Σ Γ y m A mA s' ->
        normal_form_eqb Σ n m = true
  | nj_normal_whnf Γ x n A nA s =>
      forall y m mA s' T,
        whne Σ Γ x -> whne Σ Γ y ->
        cumulSpec0 typing Σ Γ Conv x y T ->
        deep_normal_whnf Σ Γ y m A mA s' ->
        normal_form_eqb Σ n m = true
  | nj_args Γ args Ξ n =>
      forall Δ0 ss Ξ1 args' n',
        Ξ = subst_telescope ss 0 Ξ1 ->
        conv_subslet (Σ := Σ) Γ ss ss Δ0 ->
        wf_tele Σ (Γ ,,, Δ0) Ξ1 ->
        All2 (nf_arg_rel Γ) args args' ->
        deep_args Σ Γ args' Ξ n' ->
        normal_form_eqb Σ n n' = true
  | _ => unit
  end.

Lemma neutral_form_aux (hretype : @DeepNormalRetype cf Σ) {j}
    (h : certified_derivation Σ j) : neutral_form_prop j.
Proof.
  induction h; cbn [neutral_form_prop]; try exact tt.
  (* dn_normal_red: a neutral does not move, and the type's weak-head normal
     form is the same on both sides *)
  - intros y m mA s' T0 hx hy hc hm.
    pose proof (hAs := normal_derivation_type_sorting Σ _ h1).
    pose proof (hAs' := deep_type_has_type Σ _ _ _ _
      (deep_normal_boundary Σ _ _ _ _ _ _ hm)).
    pose proof (eprop := sort_is_prop_unique wfΣ hNorm hInj hAs hAs').
    rw e in eprop.
    destruct (deep_normal_reduction_certificate hm (eq_sym eprop))
      as [A2 [y1 [[hrA2 hrt2] hw2]]].
    pose proof (eA := normal_derivation_determinism wfΣ hNorm hInj _ h1
      A2 s' hrA2).
    subst A2.
    destruct (deep_red_term_parts hrt2) as [ry _].
    pose proof (ey := whred_from_whnf wfΣ hNorm hInj ry
      (dn_whnf_ne Σ Γ y hy)).
    subst y1.
    destruct (deep_red_term_parts h2) as [rx _].
    pose proof (ex := whred_from_whnf wfΣ hNorm hInj rx
      (dn_whnf_ne Σ Γ t hx)).
    subst t'.
    exact (IHh3 y m mA s' T0 hx hy hc hw2).
  (* dn_normal_proof: at a proposition both forms record the type alone *)
  - intros y m mA s' T0 hx hy hc hm.
    pose proof (hAs := deep_type_has_type Σ _ _ _ _ h).
    pose proof (hAs' := deep_type_has_type Σ _ _ _ _
      (deep_normal_boundary Σ _ _ _ _ _ _ hm)).
    pose proof (eprop := sort_is_prop_unique wfΣ hNorm hInj hAs hAs').
    rw (deep_normal_prop_form hm (eq_sym eprop)).
    cbn [normal_form_eqb].
    exact (deep_type_unique wfΣ hNorm hInj h
      (deep_normal_boundary Σ _ _ _ _ _ _ hm)).1.
  (* the five rules whose subject is a value: a neutral is not one *)
  - intros y m mA s' T0 hx hy hc hm. exfalso. now eapply deep_whne_not_sort.
  - intros y m mA s' T0 hx hy hc hm. exfalso. now eapply deep_whne_not_product.
  (* dn_normal_fun: the eta-long case, and the eta body is a premise *)
  - intros y m mA s' T0 hx hy hc hm.
    pose proof (hyP := normal_derivation_typing Σ _ hm).
    destruct (normal_whnf_fun_form hy hm)
      as [mA1 [mB1 [mb [[[-> gA1] gB1] gb]]]].
    pose proof (wfext := typing_wf_local
      (deep_normal_soundness Σ _ _ _ _ _ _ h3)).
    pose proof (hPl := weaken1 wfext t0). cbn [lift] in hPl.
    destruct (inversion_tProd hPl) as [hjl hBl].
    pose proof (hfl := weaken1 wfext t). cbn [lift] in hfl.
    pose proof (hgl := weaken1 wfext hyP). cbn [lift] in hgl.
    pose proof (hrel0 := type_Rel Σ (Γ ,, vass na sA A) 0 (vass na sA A)
      wfext eq_refl).
    cbn [decl_type vass] in hrel0.
    assert (hr0 : whne Σ (Γ ,, vass na sA A) (tRel 0))
      by (apply dn_whne_rel; reflexivity).
    assert (hxw : whne Σ (Γ ,, vass na sA A) (lift0 1 f)).
    { rw /whne lift_rename.
      exact (certified_derivation_rename hx (Γ ,, vass na sA A)
        (lift_renaming 1 0) (nren_weaken1 wfext)). }
    assert (hyw : whne Σ (Γ ,, vass na sA A) (lift0 1 y)).
    { rw /whne lift_rename.
      exact (certified_derivation_rename hy (Γ ,, vass na sA A)
        (lift_renaming 1 0) (nren_weaken1 wfext)). }
    pose proof (hax := whne_app_of_whne (na := na) (sA := sA) (sB := sB)
      (A := lift0 1 A) (B := lift 1 1 B) hfl hxw hr0).
    pose proof (hay := whne_app_of_whne (na := na) (sA := sA) (sB := sB)
      (A := lift0 1 A) (B := lift 1 1 B) hgl hyw hr0).
    pose proof (hcP := conversion_along_cumul_path Γ Conv f y T0
      (tProd na sA sB A B)
      (typing_unique_path wfΣ Γ f T0 (tProd na sA sB A B)
         (cumul_typing wfΣ Γ Conv f y T0 hc).1 t) hc).
    pose proof (hcl := nren_cumul (nren_weaken1 wfext) t hcP).
    rw -!lift_rename in hcl. cbn [lift] in hcl.
    assert (hcapp : cumulSpec0 typing Σ (Γ ,, vass na sA A) Conv
      (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 f) (tRel 0))
      (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 y) (tRel 0))
      ((lift 1 1 B) {0 := tRel 0})).
    { eapply cumul_App;
        [reflexivity|apply compare_sort_refl
        |exact (typing_wf_sort wfΣ (unlift_TypUniv hjl))
        |apply compare_sort_refl|exact (typing_wf_sort wfΣ hBl)
        |exact hjl| | |exact hcl|].
      - apply cumul_Refl. exact (unlift_TypUniv hjl).
      - apply cumul_Refl. exact hBl.
      - apply cumul_Refl. exact hrel0. }
    rw subst_rel0_lift_id in hcapp.
    pose proof (eb := IHh3 _ mb mB1 sB _ hax hay hcapp gb).
    pose proof (eA := (deep_type_unique wfΣ hNorm hInj h1 gA1).1).
    pose proof (eB := (deep_type_unique wfΣ hNorm hInj h2 gB1).1).
    cbn [normal_form_eqb].
    rw !eqb_refl !normal_sort_eqb_refl eA eB eb //.
  - intros y m mA s' T0 hx hy hc hm. exfalso. now eapply deep_whne_not_ind.
  - intros y m mA s' T0 hx hy hc hm. exfalso.
    pose proof (hv := whne_not_value_former _ _ hx). discriminate hv.
  (* dn_normal_record: the eta-record case, and the expansion's walk is a
     premise, each of whose positions carries a field's own type *)
  - intros y m mA s' T0 hx hy hc hm.
    pose proof (hyT := normal_derivation_typing Σ _ hm).
    destruct (normal_whnf_record_form (proj1 d) e hm)
      as [cd' [ny [[hcd' ->] hay]]].
    pose proof (ecd := proj2 d). rw ecd in hcd'. injection hcd' as ecd2.
    subst cd'.
    cbn [normal_form_eqb].
    rw !eqb_refl !normal_form_eqb_refl /=.
    pose proof (hPs := normal_derivation_type_sorting Σ _ h1).
    destruct (inversion_tInd hPs) as [md' [id' [_ [hdi [hu _]]]]].
    assert (hu' : consistent_instance_ext Σ mdecl.(ind_universes) u).
    { pose proof (hd1 := proj1 d). pose proof (hd2 := hdi).
      unshelve eapply declared_inductive_to_gen in hd1, hd2; tea.
      destruct (declared_inductive_inj hd1 hd2) as [emd _]. subst. exact hu. }
    refine (IHh2 [] [] (List.rev (cstr_telescope ind mdecl cdecl u)) _ ny
              (eq_sym (subst_telescope_empty 0 _)) (conv_subslet_nil Γ)
              (wf_tele_cstr (typing_wf_local t0) d hu') _ hay).
    apply All2_app.
    + apply All2_refl. intro a. exact (inl eq_refl).
    + exact (record_projections_conv d e
               (normal_derivation_type_sorting Σ _ h1) hx hy t0 hyT hc).
  - intros y m mA s' T0 hx hy hc hm. exfalso. now eapply whne_not_mkApps_cofix.
  (* dn_normal_neutral: the form IS the neutral form, which [Property2]
     compares *)
  - intros y0 m mA s2 T0 hx hy hc hm.
    destruct (normal_whnf_of_whne hy y e hm) as [Ay [sy hny]].
    exact (hne Γ t y0 T0 n m A' Ay s' sy hx hy hc h2 hny).
  (* the three walk rules *)
  - intros Δ0 ss Ξ1 args' n' eΞ hss hwt hall hr.
    depelim hall. depelim hr. reflexivity.
  - intros Δ0 ss Ξ1 args' n' eΞ hss hwt hall hr.
    pose proof (hwG := typing_wf_local (normal_derivation_typing Σ _ h2)).
    destruct Ξ1 as [|d0 Ξ2];
      [rw /subst_telescope /= in eΞ; discriminate eΞ|].
    rw (subst_telescope_cons ss 0 d0 Ξ2) in eΞ.
    pose proof (eh := f_equal (List.hd d0) eΞ).
    pose proof (et := f_equal (@List.tl context_decl) eΞ).
    cbn [List.hd List.tl] in eh, et.
    depelim hwt.
    2:{ exfalso. pose proof (eb := f_equal decl_body eh). discriminate eb. }
    pose proof (eA := f_equal decl_type eh).
    cbn [decl_type map_decl vass] in eA. subst Δ. subst A.
    depelim hall. depelim hr.
    pose proof (hat := normal_derivation_typing Σ _ h2).
    pose proof (hyt := normal_derivation_typing Σ _ hr2).
    assert (hrefl : conv_subslet (Σ := Σ) Γ (a :: ss) (a :: ss)
                      (Δ0 ,, vass na0 s0 A0)).
    { eapply conv_subslet_ass; [exact hss|exact hat|exact hat|].
      apply cumul_Refl. exact hat. }
    destruct n as [->|[[hwa hwb] [Ta hcv]]].
    + pose proof (e1 := (deep_normal_unique wfΣ hNorm hInj h2 hr2).1).
      pose proof (e2 := IHh3 (Δ0 ,, vass na0 s0 A0) (_ :: ss) _ _ nargs0
        (subst_telescope_cons_subst ss _ _) hrefl hwt hall hr3).
      cbn [normal_form_eqb]. rw e1 e2 //.
    + pose proof (e1 := IHh2 _ _ _ _ Ta hwa hwb hcv hr2).
      assert (hcvA : cumulSpec0 typing Σ Γ Conv a y (subst0 ss A0)).
      { exact (conversion_along_cumul_path Γ Conv a y Ta (subst0 ss A0)
          (typing_unique_path wfΣ Γ a Ta (subst0 ss A0)
             (cumul_typing wfΣ Γ Conv a y Ta hcv).1 hat) hcv). }
      assert (hss2 : conv_subslet (Σ := Σ) Γ (a :: ss) (y :: ss)
                       (Δ0 ,, vass na0 s0 A0)).
      { eapply conv_subslet_ass;
          [exact hss|exact hat|exact hyt|exact hcvA]. }
      pose proof (hr3' := hr3).
      rw (subst_telescope_cons_subst ss y Ξ2) in hr3'.
      destruct (args_subst_move hretype Γ _
                  (Δ0 ,, vass na0 s0 A0) (a :: ss) (y :: ss) l' nargs0
                  hwG hss2 hwt hr3') as [n2 [hr4 e3]].
      rw -(subst_telescope_cons_subst ss a Ξ2) in hr4.
      pose proof (e2 := IHh3 (Δ0 ,, vass na0 s0 A0) (a :: ss) _ _ n2
        (subst_telescope_cons_subst ss a _) hrefl hwt hall hr4).
      cbn [normal_form_eqb].
      rw e1 (normal_form_eqb_trans _ _ _ _ e2
               (normal_form_eqb_sym _ _ _ e3)) //.
  - intros Δ0 ss Ξ1 args' n' eΞ hss hwt hall hr.
    destruct Ξ1 as [|d0 Ξ2];
      [rw /subst_telescope /= in eΞ; discriminate eΞ|].
    rw (subst_telescope_cons ss 0 d0 Ξ2) in eΞ.
    pose proof (eh := f_equal (List.hd d0) eΞ).
    pose proof (et := f_equal (@List.tl context_decl) eΞ).
    cbn [List.hd List.tl] in eh, et.
    depelim hwt.
    1:{ exfalso. pose proof (eb := f_equal decl_body eh). discriminate eb. }
    pose proof (eA := f_equal decl_type eh).
    pose proof (eb := f_equal decl_body eh).
    cbn [decl_type decl_body map_decl vdef] in eA, eb.
    injection eb as eb'. subst Δ. subst A. subst b.
    depelim hr.
    pose proof (hwG := (All_local_env_app_inv (typing_wf_local t)).1).
    pose proof (hconvA := typing_subst_congr_list hwG hss t0).
    pose proof (hconvb := typing_subst_congr_list hwG hss t).
    pose proof (hbl := (cumul_typing wfΣ Γ Conv _ _ _ hconvb).1).
    assert (hss2 : conv_subslet (Σ := Σ) Γ
                     (subst0 ss b0 :: ss) (subst0 ss b0 :: ss)
                     (Δ0 ,, vdef na0 s0 b0 A0)).
    { eapply conv_subslet_def; [exact hss|exact hbl|exact hbl|].
      apply cumul_Refl. exact hbl. }
    exact (IHh (Δ0 ,, vdef na0 s0 b0 A0) (subst0 ss b0 :: ss) _ args' n'
      (subst_telescope_cons_subst ss (subst0 ss b0) _)
      hss2 hwt hall hr).
Qed.

(** The neutral form lemma, read off the induction. *)
Theorem complete_of_neutral (hretype : @DeepNormalRetype cf Σ)
    {Γ x y T A n m nA mA s0 s1} :
  whne Σ Γ x -> whne Σ Γ y ->
  cumulSpec0 typing Σ Γ Conv x y T ->
  deep_normal Σ Γ x n A nA s0 ->
  deep_normal Σ Γ y m A mA s1 ->
  normal_form_eqb Σ n m = true.
Proof.
  intros hx hy hc hn hm.
  exact (neutral_form_aux hretype hn y m mA s1 T hx hy hc hm).
Qed.

(** The neutral form lemma read at two REDUCTS.  This is the shape the
    congruences use: each side's normalization reduces to a weak-head normal
    form before reading anything, so what has to be compared are the forms
    read at those two reducts, and when both reducts are neutral the
    comparison is injectivity of neutrals.  The two sides' conversion is
    carried to the common type by the conversion each reduction is. *)
Lemma complete_of_whne_at_reducts (hretype : @DeepNormalRetype cf Σ)
    {Γ x y T A X Y n m nA mA s s'} :
  cumulSpec0 typing Σ Γ Conv x y T ->
  deep_red_term Σ Γ x X A s -> deep_red_term Σ Γ y Y A s' ->
  deep_normal_whnf Σ Γ X n A nA s -> deep_normal_whnf Σ Γ Y m A mA s' ->
  whne Σ Γ X -> whne Σ Γ Y ->
  normal_form_eqb Σ n m = true.
Proof.
  intros hc hrt hrt2 hw hw2 hX hY.
  pose proof (sx := normal_derivation_atom_sound wfΣ _ hrt).
  pose proof (sy := normal_derivation_atom_sound wfΣ _ hrt2).
  pose proof (hcA := conversion_along_cumul_path Γ Conv x y T A
    (typing_unique_path wfΣ Γ x T A
       (cumul_typing wfΣ Γ Conv x y T hc).1 (fst sx)) hc).
  assert (hcr : cumulSpec0 typing Σ Γ Conv X Y A).
  { pose proof (hcl := wf_local_closed_context (typing_wf_local (fst sx))).
    eapply cumul_Trans; [exact hcl| |].
    - eapply cumul_Sym. exact (snd sx).
    - eapply cumul_Trans; [exact hcl|exact hcA|exact (snd sy)]. }
  exact (neutral_form_aux hretype hw Y m mA s' A hX hY hcr hw2).
Qed.

(** A congruence whose two sides are STUCK is free.  If the weak-head normal
    form of each side is neutral, then injectivity of neutrals compares the
    forms read at those two reducts, and the forms read at the sides
    themselves are those same ones, since a normalization reduces to weak-head
    normal form before reading anything.  Nothing about the subterms is
    used: this is the half of a congruence that costs nothing. *)
Lemma complete_of_whne_reducts (hretype : @DeepNormalRetype cf Σ) {Γ x y T} :
  cumulSpec0 typing Σ Γ Conv x y T ->
  (forall x1 A s, deep_red_term Σ Γ x x1 A s -> whne Σ Γ x1) ->
  (forall y1 A s, deep_red_term Σ Γ y y1 A s -> whne Σ Γ y1) ->
  ComparisonCompleteAt (Σ := Σ) Γ x y T.
Proof.
  intros hc hxne hyne n m nA mA s s' hn hm.
  pose proof (hA := deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ hn)).
  pose proof (hA' := deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ hm)).
  pose proof (eprop := sort_is_prop_unique wfΣ hNorm hInj hA hA').
  destruct (Sort.is_prop s) eqn:hp.
  - exact (complete_proof_case wfΣ hNorm hInj hp (eq_sym eprop) hn hm).
  - destruct (deep_normal_reduction_certificate hn hp)
      as [A1 [x1 [[hrA hrt] hw]]].
    destruct (deep_normal_reduction_certificate hm (eq_sym eprop))
      as [A2 [y1 [[hrA2 hrt2] hw2]]].
    (* the type's weak-head reduct is the same on both sides *)
    pose proof (eA := normal_derivation_determinism wfΣ hNorm hInj _ hrA
      A2 s' hrA2).
    subst A2.
    exact (complete_of_whne_at_reducts hretype hc hrt hrt2 hw hw2
      (hxne x1 A1 s hrt) (hyne y1 A1 s' hrt2)).
Qed.

(** One inductive cannot be both relevant and irrelevant.  Every rule that
    takes an irrelevant case apart carries its own declaration of the
    inductive, so ruling those rules out at a relevant inductive is this
    one-line clash. *)
Lemma declared_inductive_relevance_clash {ind md id md' id'} :
  declared_inductive Σ ind md id -> declared_inductive Σ ind md' id' ->
  id.(ind_relevance) = Relevant -> id'.(ind_relevance) = Irrelevant -> False.
Proof.
  intros h1 h2 e1 e2.
  unshelve eapply declared_inductive_to_gen in h1, h2; tea.
  destruct (declared_inductive_inj h1 h2) as [emd eid]. congruence.
Qed.

(** Only four step rules have a case as their subject: the scrutinee steps,
    iota fires, iota at an irrelevant scrutinee fires, or a cofix in the
    scrutinee unfolds.  At a RELEVANT inductive the third is ruled out by the
    relevance recorded in the irrelevant case data, and the fourth by
    [cofix_case_scrutinee_absurd], which rejects the typing the rule carries.
    So such a reduction walks the scrutinee and then either stops at a case
    node or fires iota once the scrutinee has reached a constructor. *)
Lemma case_whred_inv {j} (h : certified_derivation Σ j) :
  match j return Type with
  | nj_red Γ t X =>
      forall ci p c brs md id,
        t = tCase ci p c brs ->
        declared_inductive Σ ci.(ci_ind) md id ->
        id.(ind_relevance) = Relevant ->
        (∑ c2, whred Σ Γ c c2 × (X = tCase ci p c2 brs))
        + (∑ k u args br,
             whred Σ Γ c (tConstruct ci.(ci_ind) k u args)
             × nth_error brs k = Some br
             × whred Σ Γ (iota_red ci.(ci_npar) p args br) X)
  | _ => unit
  end.
Proof.
  induction h; try exact tt.
  (* dn_red_refl: the node has not moved *)
  - intros ci p c brs md id e hd hrel.
    left. exists c. split; [apply dn_red_refl|exact e].
  (* dn_red_step: inspect the first step *)
  - intros ci p c brs md id e hd hrel. subst t.
    depelim h1.
    (* the two fixpoint rules read the node as an application, which a case
       node is not *)
    all: try solve [exfalso;
      match goal with
      | H : tCase _ _ _ _ = mkApps (tFix _ _) _ |- _ =>
          exact (mkApps_fix_not_case H)
      end].
    (* dn_iota *)
    + right. eexists _, _, _, _. split; [|split].
      * apply dn_red_refl.
      * eassumption.
      * exact h2.
    (* dn_iota_irrel: the inductive would have to be irrelevant *)
    + exfalso.
      exact (declared_inductive_relevance_clash hd (ic_declared d) hrel
        (ic_relevance d)).
    (* dn_cofix_case: a cofix cannot be the scrutinee of a typed case *)
    + exfalso. refine (PCUICComputationalNormalSound.ComputationalSoundness.cofix_case_scrutinee_absurd
        wfΣ hInj _). eassumption.
    (* dn_step_case: the scrutinee stepped *)
    + match goal with
      | hs : certified_derivation Σ (nj_step _ _ ?cc) |- _ =>
          destruct (IHh2 ci p cc brs md id eq_refl hd hrel)
            as [[c2 [r2 e2]]|[k [u [args [br [r2 [enth r3]]]]]]]
      end.
      * left. exists c2. split; [|exact e2].
        eapply dn_red_step; [|exact r2]. eassumption.
      * right. exists k, u, args, br. split; [|split]; [|exact enth|exact r3].
        eapply dn_red_step; [|exact r2]. eassumption.
Qed.

(** The same analysis read at a weak-head normal form.  A case node in
    weak-head normal form is neutral, and at a relevant inductive its
    scrutinee is then neutral too. *)
Lemma case_whnf_reduct {Γ ci p c brs md id X} :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  whred Σ Γ (tCase ci p c brs) X -> whnf Σ Γ X ->
  (∑ c2, whred Σ Γ c c2 × whne Σ Γ c2 × (X = tCase ci p c2 brs))
  + (∑ k u args br,
       whred Σ Γ c (tConstruct ci.(ci_ind) k u args)
       × nth_error brs k = Some br
       × whred Σ Γ (iota_red ci.(ci_npar) p args br) X).
Proof.
  intros hd hrel r hw.
  destruct (case_whred_inv r ci p c brs md id eq_refl hd hrel)
    as [[c2 [r2 e2]]|hio]; [|right; exact hio].
  left. exists c2. split; [exact r2|]. subst X.
  pose proof (hwne := whnf_case_whne hw).
  depelim hwne.
  (* the three neutral fixpoint rules read the node as an application *)
  all: try solve [exfalso;
    match goal with
    | H : tCase _ _ _ _ = mkApps (tFix _ _) _ |- _ =>
        exact (mkApps_fix_not_case H)
    end].
  (* dn_whne_case: the scrutinee is neutral, which is what we wanted *)
  - split; [assumption|reflexivity].
  (* dn_whne_case_irrel, dn_whne_case_empty: the inductive would have to be
     irrelevant *)
  - exfalso.
    exact (declared_inductive_relevance_clash hd (ic_declared d) hrel
      (ic_relevance d)).
  - exfalso.
    eapply declared_inductive_relevance_clash; [exact hd| |exact hrel|];
      eassumption.
Qed.

(** * No confusion between a constructor and a neutral

    The mixed case of the case congruence, where one scrutinee reaches a
    constructor and the other is stuck, is refuted by the scrutinees' own
    induction hypothesis: it says the two forms are comparable, and a
    constructor's form is comparable with nothing but another constructor's.
    What follows is that argument, in pieces. *)

Lemma declared_inductive_eta_clash {ind md id md' id'} :
  declared_inductive Σ ind md id -> declared_inductive Σ ind md' id' ->
  eta_record id = false -> eta_record id' = true -> False.
Proof.
  intros h1 h2 e1 e2.
  unshelve eapply declared_inductive_to_gen in h1, h2; tea.
  destruct (declared_inductive_inj h1 h2) as [emd eid]. congruence.
Qed.

Lemma whne_construct_absurd {Γ i k u args} :
  whne Σ Γ (tConstruct i k u args) -> False.
Proof.
  intro h. pose proof (hv := whne_not_value_former _ _ h). discriminate hv.
Qed.

Lemma deep_neutral_construct_absurd {Γ i k u args n A s} :
  deep_neutral Σ Γ (tConstruct i k u args) n A s -> False.
Proof.
  intro h.
  pose proof (hv := neutral_not_value_former wfΣ _ _ _ _ _ h). discriminate hv.
Qed.

(** None of the six neutral rules reads a constructor's form. *)
Lemma neutral_form_not_construct {j} (h : certified_derivation Σ j) :
  match j return Type with
  | nj_neutral _ _ n _ _ =>
      forall i k nu nargs, n = nfConstruct i k nu nargs -> False
  | _ => unit
  end.
Proof.
  induction h; try exact tt; intros i0 k0 nu0 nargs0 eq0.
  all: try discriminate eq0.
  all: eauto.
Qed.

(** A constructor's normalization reads its own index and instance.  Eta at a
    record would read the record's constructor instead, whatever the term is,
    and that is what the eta hypothesis rules out. *)
Lemma normal_whnf_construct_form {Γ i kk uu aa n v params nA s md id} :
  declared_inductive Σ i md id -> eta_record id = false ->
  deep_normal_whnf Σ Γ (tConstruct i kk uu aa) n (tInd i v params) nA s ->
  ∑ nargs, n = nfConstruct i kk (normal_instance uu) nargs.
Proof.
  intros hd hrec hc. unfold deep_normal_whnf in hc. depelim hc.
  all: try solve [eexists; reflexivity].
  all: try solve [exfalso;
    eapply declared_inductive_eta_clash; [exact hd|exact (proj1 d)|exact hrec|eassumption]].
  all: try solve [exfalso; eapply mkApps_cofix_not_construct; eassumption].
  all: try solve [exfalso; eapply deep_neutral_construct_absurd; eassumption].
Qed.

(** A neutral's does not. *)
Lemma normal_whnf_neutral_not_construct {Γ y m i v params mA s md id} :
  declared_inductive Σ i md id -> eta_record id = false -> whne Σ Γ y ->
  deep_normal_whnf Σ Γ y m (tInd i v params) mA s ->
  forall i' k' nu' nargs', m = nfConstruct i' k' nu' nargs' -> False.
Proof.
  intros hd hrec hy h. unfold deep_normal_whnf in h. depelim h.
  (* the value formers: a neutral is none of them *)
  all: try solve [intros i' k' nu' nargs' eq0; exfalso;
    pose proof (hv := whne_not_value_former _ _ hy); discriminate hv].
  (* what is left is eta at a record, a cofixpoint application, and the rule
     that reads the form off a neutral derivation *)
  - intros i' k' nu' nargs' eq0. exfalso.
    exact (declared_inductive_eta_clash hd (proj1 d) hrec e).
  - intros i' k' nu' nargs' eq0. exfalso.
    now eapply whne_not_mkApps_cofix; eassumption.
  - intros i' k' nu' nargs' eq0.
    exact (neutral_form_not_construct h2 i' k' nu' nargs' eq0).
Qed.

Lemma normal_form_eqb_construct_inv {i k nu nargs m} :
  normal_form_eqb Σ (nfConstruct i k nu nargs) m = true ->
  ∑ i' k' nu' nargs', m = nfConstruct i' k' nu' nargs'.
Proof.
  destruct m; cbn; intro h; try discriminate h. now do 4 eexists.
Qed.

Lemma normal_form_eqb_construct_index {i k nu na i' k' nu' na'} :
  normal_form_eqb Σ (nfConstruct i k nu na) (nfConstruct i' k' nu' na') = true ->
  (k = k') × (normal_form_eqb Σ nu nu' = true) × (normal_form_eqb Σ na na' = true).
Proof.
  cbn. intro h.
  move: h. rw 3!andb_true_iff. intros [[[hi hk] hu] ha].
  split; [|split; [exact hu|exact ha]].
  now apply eqb_eq in hk.
Qed.

(** A relevant inductive's sort is not a proposition, so a scrutinee at one
    normalizes through the weak-head machinery rather than by proof
    irrelevance.  The declared relevance pins the declared sort, and the
    sorting the normalization carries agrees with the declared one because a
    type's sortings agree on being a proposition. *)
Lemma relevant_ind_sorting_not_prop {Γ i uu pars md id s0} :
  declared_inductive Σ i md id -> id.(ind_relevance) = Relevant ->
  typing Σ Γ (tInd i uu pars) (tSort s0) -> Sort.is_prop s0 = false.
Proof.
  intros hd hrel hs.
  destruct (inversion_tInd hs) as [md' [id' [hwf [hd' [hcons hinst]]]]].
  pose proof (hd1 := hd). pose proof (hd2 := hd').
  unshelve eapply declared_inductive_to_gen in hd1, hd2; tea.
  destruct (declared_inductive_inj hd1 hd2) as [emd eid]. subst md' id'.
  pose proof (hind := type_Ind Σ Γ i uu pars md id hwf hd' hcons hinst).
  pose proof (eq0 := sort_is_prop_unique wfΣ hNorm hInj hind hs).
  rw -eq0.
  pose proof (hcompat := ind_relevance_compat
    (PCUICWeakeningEnvTyp.on_declared_inductive hd).2).
  rw hrel in hcompat.
  destruct (ind_sort id); cbn in hcompat |- *; try discriminate hcompat.
  reflexivity.
Qed.

Lemma deep_red_type_parts {Γ A A' s} :
  deep_red_type Σ Γ A A' s -> whred Σ Γ A A' * whnf Σ Γ A'.
Proof.
  intro h. unfold deep_red_type in h. depelim h. split.
  - match goal with hh : certified_derivation Σ (nj_red _ _ _) |- _ => exact hh end.
  - match goal with hh : certified_derivation Σ (nj_whnf _ _) |- _ => exact hh end.
Qed.

(** The form a scrutinee's normalization reads when its weak-head normal form
    is a constructor: the constructor's own. *)
Lemma scrutinee_construct_form {Γ c i uu pars md id k u args n0 nT0 s0} :
  declared_inductive Σ i md id -> id.(ind_relevance) = Relevant ->
  eta_record id = false ->
  deep_normal Σ Γ c n0 (tInd i uu pars) nT0 s0 ->
  whred Σ Γ c (tConstruct i k u args) ->
  ∑ nargs, n0 = nfConstruct i k (normal_instance u) nargs.
Proof.
  intros hd hrel hrec hn r.
  pose proof (hTS := deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ hn)).
  pose proof (hp := relevant_ind_sorting_not_prop hd hrel hTS).
  destruct (deep_normal_reduction_certificate hn hp) as [A1 [x [[hrA hrt] hw]]].
  pose proof (eA := whred_from_whnf wfΣ hNorm hInj
    (fst (deep_red_type_parts hrA)) (dn_whnf_ind Σ Γ i uu pars)).
  subst A1.
  pose proof (ex := whnf_reduct_unique wfΣ hNorm hInj
    (fst (deep_red_term_parts hrt)) (snd (deep_red_term_parts hrt))
    r (dn_whnf_construct Σ Γ i k u args)).
  subst x.
  exact (normal_whnf_construct_form hd hrec hw).
Qed.

(** And when it is neutral, the form is not a constructor's.  Together the two
    say that the two scrutinees of a case congruence reach weak-head normal
    forms of the same kind, since their forms are comparable. *)
Lemma scrutinee_neutral_form {Γ c i uu pars md id x n0 nT0 s0} :
  declared_inductive Σ i md id -> id.(ind_relevance) = Relevant ->
  eta_record id = false ->
  deep_normal Σ Γ c n0 (tInd i uu pars) nT0 s0 ->
  whred Σ Γ c x -> whne Σ Γ x ->
  forall i' k' nu' na', n0 = nfConstruct i' k' nu' na' -> False.
Proof.
  intros hd hrel hrec hn r hx.
  pose proof (hTS := deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ hn)).
  pose proof (hp := relevant_ind_sorting_not_prop hd hrel hTS).
  destruct (deep_normal_reduction_certificate hn hp) as [A1 [y [[hrA hrt] hw]]].
  pose proof (eA := whred_from_whnf wfΣ hNorm hInj
    (fst (deep_red_type_parts hrA)) (dn_whnf_ind Σ Γ i uu pars)).
  subst A1.
  pose proof (ey := whnf_reduct_unique wfΣ hNorm hInj
    (fst (deep_red_term_parts hrt)) (snd (deep_red_term_parts hrt))
    r (dn_whnf_ne Σ Γ x hx)).
  subst y.
  exact (normal_whnf_neutral_not_construct hd hrec hx hw).
Qed.

(** * The case congruence, assembled

    The two sides' normalizations reduce to weak-head normal forms, and
    [case_whnf_reduct] says what those can be at a relevant inductive: the
    node is still a case, hence neutral, or the scrutinee reached a
    constructor and iota fired.  Four combinations, and three of them are
    settled here.

    - Neither side moved.  Both reducts are neutral and the two sides are
      convertible, so [complete_of_whne_at_reducts] compares the forms by
      injectivity of neutrals.  Nothing about the predicate, the branches or
      the scrutinee is used: a stuck congruence is free.
    - One side moved and the other did not.  Then one scrutinee's weak-head
      normal form is a constructor and the other's is neutral, and the
      scrutinees' own induction hypothesis says their forms are comparable,
      which [scrutinee_construct_form] and [scrutinee_neutral_form] refute.
    - Both sides moved.  That is the iota case, and it is what
      [DeepCaseIota] below is. *)

(** The iota half.  Both scrutinees reach a constructor, and the same one,
    since their forms are comparable; so both nodes iota-reduce and what is
    left to compare are the two branch bodies instantiated by the two
    argument lists.  The scrutinees' comparison and the branches' comparison
    are what that should rest on, by a substitution of a LIST of arguments of
    the kind [DeepNormalSubst] performs for one declaration. *)
(** The source-node comparison and certified reductions are essential: bare
    [whred] traces carry no conversion evidence, and the former statement
    imposed no relation between the two predicates. Non-propositional sorts
    are essential too: [deep_normal_whnf] alone does not erase proofs. All
    these premises are already available in the both-moving branch of
    [rule_Case]. *)
Definition DeepCaseIota : Type :=
  forall Γ ci p p' c c' brs brs' typs indices k u u' args args' br br'
         A X Y n m nA mA s s',
    cumulSpec0 typing Σ Γ Conv c c'
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
    @ComparisonCompleteAt cf Σ Γ c c'
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
    cumul_branches (fun Δ t v B => cumulSpec0 typing Σ Δ Conv t v B
      × @ComparisonCompleteAt cf Σ Δ t v B) Γ p brs brs' typs ->
    whred Σ Γ c (tConstruct ci.(ci_ind) k u args) ->
    whred Σ Γ c' (tConstruct ci.(ci_ind) k u' args') ->
    nth_error brs k = Some br -> nth_error brs' k = Some br' ->
    whred Σ Γ (iota_red ci.(ci_npar) p args br) X ->
    whred Σ Γ (iota_red ci.(ci_npar) p' args' br') Y ->
    cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) (tCase ci p' c' brs') A ->
    deep_red_term Σ Γ (tCase ci p c brs) X A s ->
    deep_red_term Σ Γ (tCase ci p' c' brs') Y A s' ->
    Sort.is_prop s = false -> Sort.is_prop s' = false ->
    deep_normal_whnf Σ Γ X n A nA s ->
    deep_normal_whnf Σ Γ Y m A mA s' ->
    normal_form_eqb Σ n m = true.

(** The irrelevant half.  At an irrelevant inductive a case node does not
    walk its scrutinee at all: [dn_step_case] asks for the relevance.  It is
    either neutral, by [dn_whne_case_irrel] or [dn_whne_case_empty], or it
    reduces by [dn_iota_irrel] to the one branch's body.  The two sides can
    disagree on which, since the data each carries is its own, and that is
    what the irrelevant iota guard is about, so this obligation is where that
    guard belongs rather than in the four-way analysis above.  The
    computational relation's own guard is proved, as
    [comp_irrelevant_iota_guard_conversion] of
    [Conversion/PCUICComputationalNormalComparison.v], which is where to look
    when discharging this. *)
Definition DeepCaseIrrel : Type :=
  forall Γ ci p p' c c' brs brs' md id A n m nA mA s s',
    declared_inductive Σ ci.(ci_ind) md id ->
    id.(ind_relevance) = Irrelevant ->
    cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) (tCase ci p' c' brs') A ->
    deep_normal Σ Γ (tCase ci p c brs) n A nA s ->
    deep_normal Σ Γ (tCase ci p' c' brs') m A mA s' ->
    normal_form_eqb Σ n m = true.

Lemma rule_Case (hretype : @DeepNormalRetype cf Σ)
    (hiota : DeepCaseIota) (hirrel : DeepCaseIrrel) :
  forall Γ ci p p' ps ps' c c' brs brs' typs indices indices' mdecl idecl,
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    compare_sort Σ Conv ps ps' ->
    typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p)
      p.(preturn) (tSort ps) ->
    case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
      typing Σ Γ ci p ps mdecl idecl indices
      (case_predicate_context ci.(ci_ind) mdecl idecl p) ->
    case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
      typing Σ Γ ci p ps mdecl idecl
      (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p) brs ->
    typing Σ Γ
      (case_type (case_predicate_context ci.(ci_ind) mdecl idecl p) p indices c)
      (tSort ps) ->
    typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p')
      p'.(preturn) (tSort ps') ->
    case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
      typing Σ Γ ci p' ps' mdecl idecl indices'
      (case_predicate_context ci.(ci_ind) mdecl idecl p') ->
    case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
      typing Σ Γ ci p' ps' mdecl idecl
      (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p') p') brs' ->
    cumul_predicate (fun Δ t v B => cumulSpec0 typing Σ Δ Conv t v B
        × @ComparisonCompleteAt cf Σ Δ t v B)
      (compare_universe Σ Conv) Γ p p'
      (List.rev (ind_telescope mdecl idecl p.(puinst))) ps ->
    cumulSpec0 typing Σ Γ Conv c c'
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
    @ComparisonCompleteAt cf Σ Γ c c'
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
    cumul_branches (fun Δ t v B => cumulSpec0 typing Σ Δ Conv t v B
      × @ComparisonCompleteAt cf Σ Δ t v B) Γ p brs brs' typs ->
    typing Σ Γ (tCase ci p' c' brs')
      (case_type (case_predicate_context ci.(ci_ind) mdecl idecl p) p indices c) ->
    @ComparisonCompleteAt cf Σ Γ (tCase ci p c brs) (tCase ci p' c' brs')
      (case_type (case_predicate_context ci.(ci_ind) mdecl idecl p) p indices c).
Proof.
  intros Γ ci p p' ps ps' c c' brs brs' typs indices indices' mdecl idecl
    hd esort hret hside hbr htype hret' hside' hbr' hpred hcc ihc hbrs htype'.
  (* the node conversion, rebuilt from the rule's own premises *)
  assert (hnode : cumulSpec0 typing Σ Γ Conv (tCase ci p c brs)
      (tCase ci p' c' brs')
      (case_type (case_predicate_context ci.(ci_ind) mdecl idecl p) p indices c)).
  { eapply cumul_Case; try eassumption.
    - exact (cumul_predicate_impl hpred (fun Δ t v B h => fst h)).
    - exact (cumul_branches_impl hbrs (fun Δ t v B h => fst h)). }
  intros n m nA mA s s' hn hm.
  pose proof (hTS := deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ hn)).
  pose proof (hTS' := deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ hm)).
  pose proof (eprop := sort_is_prop_unique wfΣ hNorm hInj hTS hTS').
  destruct (Sort.is_prop s) eqn:hp.
  { exact (complete_proof_case wfΣ hNorm hInj hp (eq_sym eprop) hn hm). }
  (* the declared relevance decides whether the node walks its scrutinee *)
  destruct (idecl.(ind_relevance)) eqn:hrel.
  2:{ exact (hirrel Γ ci p p' c c' brs brs' mdecl idecl _ n m nA mA s s'
        hd hrel hnode hn hm). }
  (* both sides reduce to a weak-head normal form, at one type *)
  destruct (deep_normal_reduction_certificate hn hp)
    as [A1 [X [[hrA hrt] hw]]].
  destruct (deep_normal_reduction_certificate hm (eq_sym eprop))
    as [A2 [Y [[hrA2 hrt2] hw2]]].
  pose proof (eA := normal_derivation_determinism wfΣ hNorm hInj _ hrA
    A2 s' hrA2).
  subst A2.
  destruct (deep_red_term_parts hrt) as [rX hX].
  destruct (deep_red_term_parts hrt2) as [rY hY].
  (* the match is not on a record, and the scrutinee's type is the one the
     side conditions instantiate *)
  pose proof (hside0 := hside).
  destruct hside0 as [enpars wfpred cons0 wfpctx convpctx allowelim
    elimrel indinst notcofin noeta indeq sorteq].
  destruct (cumul_typing wfΣ Γ Conv c c' _ hcc) as [hc1 hc2].
  pose proof (hindsort := type_Ind Σ Γ ci.(ci_ind) p.(puinst)
    (p.(pparams) ++ indices) mdecl idecl (typing_wf_local hc1) hd cons0 indinst).
  destruct (deep_type_normalization_in hc1 hindsort) as [nT0 [n0 hn0]].
  destruct (deep_type_normalization_in hc2 hindsort) as [nT1 [n1 hn1]].
  pose proof (eforms := ihc n0 n1 nT0 nT1 _ _ hn0 hn1).
  (* and now the four combinations *)
  destruct (case_whnf_reduct hd hrel rX hX)
    as [[c2 [rc2 [hc2ne eX]]]|[k [u [args [br [rk [enth rio]]]]]]];
  destruct (case_whnf_reduct hd hrel rY hY)
    as [[c2' [rc2' [hc2ne' eY]]]|[k' [u' [args' [br' [rk' [enth' rio']]]]]]].
  (* neither side moved *)
  - subst X Y.
    exact (complete_of_whne_at_reducts hretype hnode hrt hrt2 hw hw2
      (whnf_case_whne hX) (whnf_case_whne hY)).
  (* the right side moved and the left did not *)
  - exfalso.
    destruct (scrutinee_construct_form hd hrel noeta hn1 rk') as [nargs' en1].
    subst n1.
    destruct (normal_form_eqb_construct_inv
      (normal_form_eqb_sym Σ _ _ eforms)) as [i2 [k2 [nu2 [na2 en0]]]].
    exact (scrutinee_neutral_form hd hrel noeta hn0 rc2 hc2ne
      i2 k2 nu2 na2 en0).
  (* the left side moved and the right did not *)
  - exfalso.
    destruct (scrutinee_construct_form hd hrel noeta hn0 rk) as [nargs en0].
    subst n0.
    destruct (normal_form_eqb_construct_inv eforms)
      as [i2 [k2 [nu2 [na2 en1]]]].
    exact (scrutinee_neutral_form hd hrel noeta hn1 rc2' hc2ne'
      i2 k2 nu2 na2 en1).
  (* both sides moved: the same constructor, by the scrutinees' forms *)
  - destruct (scrutinee_construct_form hd hrel noeta hn0 rk) as [nargs en0].
    destruct (scrutinee_construct_form hd hrel noeta hn1 rk') as [nargs' en1].
    subst n0 n1.
    destruct (normal_form_eqb_construct_index eforms) as [ek _].
    subst k'.
    exact (hiota Γ ci p p' c c' brs brs' typs indices k u u' args args' br br'
      A1 X Y n m nA mA s s' hcc ihc hbrs rk rk' enth enth' rio rio'
      (conversion_retype wfΣ hnode (normal_derivation_atom_sound wfΣ _ hrt).1)
      hrt hrt2 hp (eq_sym eprop) hw hw2).
Qed.

(** * The projection congruence

    A projection's inductive is a record, so BOTH scrutinees' normal forms are
    eta-expanded: whatever the two scrutinees are, their forms at the record
    type are the record's constructor applied to the parameters and to the
    projections, and the field in which this projection sits holds the normal
    form of the very node the congruence is about.  The congruence is
    therefore the scrutinees' induction hypothesis read at one position, with
    no analysis of what the two nodes reduce to. *)

(** A declared projection makes its inductive an eta-record.  The block's own
    [onProjections] says that an inductive with projections has one
    constructor, no indices, and as many projections as the constructor has
    fields, which is exactly what [eta_record] tests. *)
Lemma declared_projection_eta_record {pr md id cd pd} :
  declared_projection Σ pr md id cd pd -> eta_record id = true.
Proof.
  intros [[hdi hcd] [hnth hnp]].
  pose proof (ho := (PCUICWeakeningEnvTyp.on_declared_inductive hdi).2.(onProjections)).
  unfold eta_record.
  (* the destructs abstract these occurrences in the hypotheses as well *)
  destruct (ind_projs id) as [|pd0 ps] eqn:eprojs.
  { destruct (proj_arg pr); discriminate hnth. }
  destruct (ind_ctors id) as [|cd0 [|cd1 cs]] eqn:ectors.
  - cbn in hcd. discriminate hcd.
  - cbn in ho. destruct ho as [hone hnoidx helim hall hproj].
    destruct (ind_indices id) eqn:eidx.
    + apply Nat.eqb_eq. rw eprojs in hall. exact hall.
    + cbn in hnoidx. discriminate hnoidx.
  - cbn in ho. destruct ho.
Qed.

(** A projection reduces with its scrutinee, and that rule asks for nothing:
    unlike the match's, it carries no typing and no relevance. *)
Lemma whred_proj_aux {j} (h : certified_derivation Σ j) :
  match j return Type with
  | nj_red Γ c c1 =>
      forall pr uu pars sr,
        whred Σ Γ (tProj pr uu pars sr c) (tProj pr uu pars sr c1)
  | _ => unit
  end.
Proof.
  induction h; try exact tt; intros pr uu pars sr.
  - apply dn_red_refl.
  - eapply dn_red_step; [apply dn_step_proj; exact h1|exact (IHh2 pr uu pars sr)].
Qed.

Lemma whred_proj {Γ pr uu pars sr c c1} :
  whred Σ Γ c c1 -> whred Σ Γ (tProj pr uu pars sr c) (tProj pr uu pars sr c1).
Proof. intro r. exact (whred_proj_aux r pr uu pars sr). Qed.

(** An argument walk over a non-empty list reads its head's normal form into
    the head of its own form.  A [vdef] entry of the telescope consumes no
    argument and contributes no form, which is why this is an induction and
    not a case analysis. *)
Lemma deep_args_cons_form {j} (h : certified_derivation Σ j) :
  match j return Type with
  | nj_args Γ l Ξ nargs =>
      match l return Type with
      | [] => unit
      | a :: rest =>
          ∑ m mA A s1 nrest, (nargs = nfCons m nrest)
            × deep_normal Σ Γ a m A mA s1
            × (∑ Ξ', deep_args Σ Γ rest Ξ' nrest)
      end
  | _ => unit
  end.
Proof.
  induction h; try exact tt.
  - cbn. exists na', nA, A, s, nargs.
    split; [reflexivity|].
    split; [exact h2|].
    exists (subst_telescope [a] 0 Δ). exact h3.
  - exact IHh.
Qed.

(** Two walks whose forms are comparable have comparable forms at every
    position. *)
Lemma deep_args_nth {Γ} i : forall l Ξ nargs l' Ξ' nargs' a a',
  deep_args Σ Γ l Ξ nargs -> deep_args Σ Γ l' Ξ' nargs' ->
  normal_form_eqb Σ nargs nargs' = true ->
  nth_error l i = Some a -> nth_error l' i = Some a' ->
  ∑ n m A A' nA mA s0 s1,
    deep_normal Σ Γ a n A nA s0 × deep_normal Σ Γ a' m A' mA s1
      × (normal_form_eqb Σ n m = true).
Proof.
  induction i as [|i ih]; intros l Ξ nargs l' Ξ' nargs' a a' h h' he hl hl'.
  - destruct l as [|b l]; [discriminate hl|].
    destruct l' as [|b' l']; [discriminate hl'|].
    cbn in hl, hl'. injection hl as eb. injection hl' as eb'. subst b b'.
    destruct (deep_args_cons_form h)
      as [m [mA [A [s1 [nrest [en [hd0 [Ξ2 hrest]]]]]]]].
    destruct (deep_args_cons_form h')
      as [m' [mA' [A' [s1' [nrest' [en' [hd1 [Ξ3 hrest']]]]]]]].
    subst nargs nargs'. cbn in he.
    apply andb_prop in he. destruct he as [he1 he2].
    exists m, m', A, A', mA, mA', s1, s1'. exact (hd0, (hd1, he1)).
  - destruct l as [|b l]; [discriminate hl|].
    destruct l' as [|b' l']; [discriminate hl'|].
    destruct (deep_args_cons_form h)
      as [m [mA [A [s1 [nrest [en [hd0 [Ξ2 hrest]]]]]]]].
    destruct (deep_args_cons_form h')
      as [m' [mA' [A' [s1' [nrest' [en' [hd1 [Ξ3 hrest']]]]]]]].
    subst nargs nargs'. cbn in he, hl, hl'.
    apply andb_prop in he. destruct he as [he1 he2].
    exact (ih l Ξ2 nrest l' Ξ3 nrest' a a' hrest hrest' he2 hl hl').
Qed.

(** Where this projection sits in the eta expansion's argument list. *)
Lemma nth_error_record_projection {ind md id u params x k pd} :
  #|params| = md.(ind_npars) ->
  nth_error id.(ind_projs) k = Some pd ->
  nth_error (params ++ record_projections ind md id u params x)
    (md.(ind_npars) + k)
  = Some (tProj (mkProjection ind md.(ind_npars) k) u params
      (subst_instance u pd.(proj_sort)) x).
Proof.
  intros hlen hk.
  (* the side condition comes first *)
  rw nth_error_app2; [rw hlen; lia|].
  rw hlen (Nat.add_comm md.(ind_npars) k) Nat.add_sub.
  rw /record_projections nth_error_mapi hk. reflexivity.
Qed.

(** Two small facts about sorts, in the shape the projection congruence needs
    them. *)
Lemma is_prop_subst_instance uu sr :
  Sort.is_prop (subst_instance_sort uu sr) = Sort.is_prop sr.
Proof. destruct sr; reflexivity. Qed.

(** Retyping along a whole PATH.  [DeepNormalRetype] moves a normalization
    across ONE conversion between types, and unicity of typing gives a chain
    of them, so the form a normalization reads is the same at any two types
    the term has.  Each intermediate type is sorted by the chain itself, which
    is what lets the term be normalized afresh there. *)
Lemma deep_normal_retype_path (hretype : @DeepNormalRetype cf Σ) {Γ t A B}
    (ch : Chain Σ Γ A B) :
  chain_target_sortings ch ->
  forall n m nA nB s s',
    deep_normal Σ Γ t n A nA s -> deep_normal Σ Γ t m B nB s' ->
    normal_form_eqb Σ n m = true.
Proof.
  induction ch as [X|X Y Z [r st] ch ih]; cbn.
  - intros _ n m nA nB s s' h h'.
    exact (deep_normal_unique wfΣ hNorm hInj h h').1.
  - intros [hY hch] n m nA nB s s' h h'.
    pose proof (ht := deep_normal_soundness Σ _ _ _ _ _ _ h).
    assert (htY : typing Σ Γ t Y) by (eapply type_Cumul; [exact ht|exact hY|exact st]).
    destruct (deep_type_normalization_in htY hY) as [nY [nn hnY]].
    exact (normal_form_eqb_trans _ _ _ _
            (hretype Γ t X Y r n nn nA nY s r st h hnY)
            (ih hch nn m nY nB r s' hnY h')).
Qed.

(** A walk compared with itself, carrying the trivial induction hypothesis as
    well as the reflexive conversion.  This is [cumul_ctx_inst_refl] in the
    flavour the congruences' parameters have. *)
Lemma cumul_ctx_inst_refl_complete {Γ args Ξ} :
  ctx_inst (typing Σ) Γ args Ξ ->
  cumul_ctx_inst (fun Δ t v B => cumulSpec0 typing Σ Δ Conv t v B
    × @ComparisonCompleteAt cf Σ Δ t v B) Γ args args Ξ.
Proof.
  induction 1 as [|na sd t i inst Ξ' hi h ih|na sd b t inst Ξ' h ih];
    [constructor| |].
  - eapply cumul_ctx_inst_ass; [|exact ih].
    exact (cumul_Refl typing Σ _ Conv i t hi,
           comparison_complete_refl wfΣ hNorm hInj Γ i t).
  - eapply cumul_ctx_inst_def. exact ih.
Qed.

(** Smashing definitions preserves the sorts of assumption declarations. *)
Lemma assumptions_prop_smash (Ξ Δ : context) :
  assumptions_prop Ξ -> assumptions_prop Δ ->
  assumptions_prop (smash_context Ξ Δ).
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih] in Ξ |- *;
    intros hΞ hΔ; [exact hΞ| |]; inversion hΔ; subst.
  - cbn. apply ih; [|assumption].
    unfold subst_context. apply assumptions_prop_fold. exact hΞ.
  - cbn. apply ih; [|assumption].
    apply List.Forall_app. split; [exact hΞ|].
    constructor; [assumption|constructor].
Qed.

(** A propositional record can eliminate into any sort only when its fields
    are propositional. The projection declaration preserves each field's sort,
    including when its telescope has local definitions. *)
Lemma declared_projection_prop_sort {pr md id cd pd} :
  declared_projection Σ pr md id cd pd ->
  Sort.is_prop id.(ind_sort) = true -> Sort.is_prop pd.(proj_sort) = true.
Proof.
  intros hd hprop.
  assert (hsort : id.(ind_sort) = sProp).
  { destruct id.(ind_sort); [reflexivity|discriminate hprop]. }
  pose proof (hdi := proj1 (proj1 hd)).
  pose proof (hrel := ind_relevance_compat (PCUICWeakeningEnvTyp.on_declared_inductive hdi).2).
  rw hsort in hrel.
  assert (hirrel : id.(ind_relevance) = Irrelevant).
  { destruct id.(ind_relevance); [discriminate hrel|reflexivity]. }
  destruct (PCUICWeakeningEnvTyp.on_declared_projection hd)
    as [[_ _] [[[_ hps] hbound] hp]].
  pose proof (hfields := irrelevant_constructor_fields hdi hirrel
    ltac:(intro sr; rw (on_projs_elim _ _ _ _ _ _ hps); reflexivity) (proj2 (proj1 hd))).
  assert (hsmash : assumptions_prop (smash_context [] cd.(cstr_args)))
    by (apply assumptions_prop_smash; [constructor|exact hfields]).
  pose proof (hargs := assumptions_prop_expand md.(ind_params)
    (smash_context [] cd.(cstr_args)) hsmash).
  change (match nth_error (smash_context [] (md.(ind_params) ,,, cd.(cstr_args)))
    (context_assumptions cd.(cstr_args) - S pr.(proj_arg)) with
    | Some d => on_proj md id pr.(proj_ind).(inductive_mind)
      pr.(proj_ind).(inductive_ind) pr.(proj_arg) pd d
    | None => False end) in hp.
  rw annotated_smash_app in hp.
  unfold app_context in hp.
  rw nth_error_app_lt in hp.
  1:{ rw expand_lets_ctx_length smash_context_length. cbn. lia. }
  destruct (nth_error (expand_lets_ctx md.(ind_params)
    (smash_context [] cd.(cstr_args)))
    (context_assumptions cd.(cstr_args) - S pr.(proj_arg))) as [d|] eqn:hn;
    [|contradiction hp].
  pose proof (hs := on_proj_sort _ _ _ _ _ _ _ hp).
  assert (hbody : d.(decl_body) = None).
  { eapply (PCUICAnnotatedProjection.annotated_assumption_nth
      (n := context_assumptions cd.(cstr_args) - S pr.(proj_arg)));
      [exact (PCUICCaseInstantiation.assumption_context_smash_nil
        (md.(ind_params) ,,, cd.(cstr_args)))|].
    rw annotated_smash_app /app_context nth_error_app_lt;
      [rw expand_lets_ctx_length smash_context_length; cbn; lia|exact hn]. }
  assert (hpd : d.(decl_body) = None -> d.(decl_sort) = sProp).
  { apply (proj1 (List.Forall_forall _ _) hargs).
    eapply nth_error_In. exact hn. }
  rw hs (hpd hbody). reflexivity.
Qed.

(** Weak-head normality depends on the function and argument, not on the
    application's stored binder, sorts, domain or codomain. This includes
    stuck and irrelevant fixpoints: their recursive argument is unchanged. *)
Lemma whnf_app_annot {Γ na sa sb A B na' sa' sb' A' B' f a} :
  whnf Σ Γ (tApp na sa sb A B f a) ->
  whnf Σ Γ (tApp na' sa' sb' A' B' f a).
Proof.
  intro hw. depelim hw. depelim hw.
  - apply dn_whnf_ne. eapply dn_whne_app; eassumption.
  - destruct args as [|x args] using rev_ind; [discriminate H|clear IHargs].
    rw mkApps_app in H. cbn in H. unfold mkApp in H. noconf H.
    apply dn_whnf_ne. rw mkApps_snoc_app.
    eapply dn_whne_fix_short; [exact e|].
    rw map_app /= in e0. rw map_app /=. exact e0.
  - destruct args as [|x args] using rev_ind; [discriminate H|clear IHargs].
    rw mkApps_app in H. cbn in H. unfold mkApp in H. noconf H.
    apply dn_whnf_ne. rw mkApps_snoc_app.
    eapply dn_whne_fix_stuck; [exact e| |exact hw].
    rw map_app /= in e0. rw map_app /=. exact e0.
  - destruct args as [|x args] using rev_ind; [discriminate H|clear IHargs].
    rw mkApps_app in H. cbn in H. unfold mkApp in H. noconf H.
    apply dn_whnf_ne. rw mkApps_snoc_app.
    destruct (lt_dec narg #|args|) as [hlt|hge].
    + rw nth_error_app_lt in e0; [exact hlt|].
      eapply dn_whne_fix_irrel; [exact e| |exact t|exact i].
      rw nth_error_app_lt; [exact hlt|exact e0].
    + rw nth_error_app_ge in e0; [lia|].
      destruct (narg - #|args|) as [|[|k]] eqn:en; cbn in e0; try discriminate.
      noconf e0.
      eapply dn_whne_fix_irrel with (a := mk_app_annot na' sa' sb' A' B' x.(aa_arg)); [exact e| |exact t|exact i].
      rw nth_error_app_ge; [lia|].
      rw en. reflexivity.
Qed.
(** Expose the last application in a fixpoint spine. A contraction below
    that last node is a function step; the remaining fixpoint rules act at
    the final argument. *)
Lemma application_step_shapes {Γ na sa sb A B f a X} :
  whred1 Σ Γ (tApp na sa sb A B f a) X ->
  (∑ na0 sa0 sb0 A0 B0 b,
     (f = tLambda na0 sa0 sb0 A0 B0 b) × (X = b{0 := a})) +
  (∑ g, whred1 Σ Γ f g × (X = tApp na sa sb A B g a)) +
  (∑ mf idx args fn,
     (f = mkApps (tFix mf idx) args) ×
     (unfold_fix mf idx = Some (#|args|, fn)) ×
     (is_constructor #|args| (map aa_arg (args ++ [mk_app_annot na sa sb A B a])) = true) ×
     (X = tApp na sa sb A B (mkApps fn args) a)) +
  (∑ mf idx args fn a',
     (f = mkApps (tFix mf idx) args) ×
     (unfold_fix mf idx = Some (#|args|, fn)) ×
     whred1 Σ Γ a a' × (X = tApp na sa sb A B f a')).
Proof.
  intro h. unfold whred1 in h. depelim h.
  all: try solve [exfalso; head_absurd].
  - left; left; left. do 6 eexists. split; reflexivity.
  - destruct args as [|x args] using rev_ind; [discriminate H|clear IHargs].
    rw mkApps_app in H. cbn in H. unfold mkApp in H. noconf H.
    pose proof (hlt := nth_error_Some_length e1).
    rw length_app /= in hlt.
    destruct (lt_dec narg #|args|) as [hpre|hlast].
    + left; left; right. exists (mkApps fn args). split.
      * rw mkApps_app in t. cbn in t. unfold mkApp in t. eapply dn_fix.
        -- exact (inversion_tApp t).2.2.1.
        -- exact e.
        -- unfold is_constructor in *. rw map_app nth_error_app_lt in e0;
             [now rw length_map|exact e0].
        -- rw nth_error_app_lt in e1; [exact hpre|exact e1].
        -- exact t0.
        -- exact i.
      * rw mkApps_app. reflexivity.
    + assert (en : narg = #|args|) by lia. subst narg.
      left; right. do 4 eexists. split; [reflexivity|].
      split; [exact e|]. split; [exact e0|]. rw mkApps_app. reflexivity.
  - destruct suffix as [|x suffix] using rev_ind; [|clear IHsuffix].
    + rw mkApps_app in H. cbn in H. unfold mkApp in H. noconf H.
      right. do 5 eexists. split; [reflexivity|].
      split; [now rw e0|]. split; [exact h|]. rw mkApps_app. reflexivity.
    + rw app_comm_cons app_assoc mkApps_app in H. cbn in H. unfold mkApp in H. noconf H.
      left; left; right.
      exists (mkApps (tFix mfix idx)
        (pre ++ mk_app_annot a0.(aa_name) a0.(aa_sdom) a0.(aa_scod)
          a0.(aa_dom) a0.(aa_cod) a' :: suffix)). split.
      * eapply dn_fix_arg; eassumption.
      * rw app_comm_cons app_assoc mkApps_app. reflexivity.
  - left; left; right. eexists. split; [exact h|reflexivity].
Qed.
(** Actual steps with different outer annotations either beta-reduce to
    the same body, or preserve the same updated function and argument. *)
Lemma application_steps_pair {Γ na sa sb A B na' sa' sb' A' B' f a X Y} :
  whred1 Σ Γ (tApp na sa sb A B f a) X ->
  whred1 Σ Γ (tApp na' sa' sb' A' B' f a) Y ->
  (X = Y) + (∑ g b, (X = tApp na sa sb A B g b) ×
                         (Y = tApp na' sa' sb' A' B' g b)).
Proof.
  intros h h'.
  destruct (application_step_shapes h)
    as [[[[na0 [sa0 [sb0 [A0 [B0 [b [ef ex]]]]]]]|[g [rg ex]]]|[mf [idx [args [fn [ef [eu [hc ex]]]]]]]]|[mf [idx [args [fn [b [ef [eu [rb ex]]]]]]]]];
  destruct (application_step_shapes h')
    as [[[[na1 [sa1 [sb1 [A1 [B1 [b' [ef' ey]]]]]]]|[g' [rg' ey]]]|[mf' [idx' [args' [fn' [ef' [eu' [hc' ey]]]]]]]]|[mf' [idx' [args' [fn' [b' [ef' [eu' [rb' ey]]]]]]]]].
  - left. subst f. noconf ef'. congruence.
  - exfalso. subst f. pose proof (step_not_value_former _ _ _ rg'); discriminate.
  - exfalso. subst f. head_absurd.
  - exfalso. subst f. head_absurd.
  - exfalso. subst f. pose proof (step_not_value_former _ _ _ rg); discriminate.
  - right. exists g, a. split; [exact ex|].
    rw (weak_head_step_unique wfΣ _ _ _ _ rg' rg) in ey. exact ey.
  - exfalso. subst f.
    destruct (normal_derivation_step_fix _ rg _ _ _ _ _ eq_refl eu') as [hlt _]. lia.
  - exfalso. subst f.
    destruct (normal_derivation_step_fix _ rg _ _ _ _ _ eq_refl eu') as [hlt _]. lia.
  - exfalso. subst f. head_absurd.
  - exfalso. subst f.
    destruct (normal_derivation_step_fix _ rg' _ _ _ _ _ eq_refl eu) as [hlt _]. lia.
  - subst f. apply mkApps_notApp_inj in ef' as [eh esp]; [|reflexivity|reflexivity].
    noconf eh. subst args'. assert (efn : fn = fn') by congruence. subst fn'.
    right. eexists _, a. split; eassumption.
  - exfalso. unfold is_constructor in hc.
    rw map_app /= -(length_map aa_arg args) nth_error_snoc_eq in hc.
    pose proof (step_not_value_former _ _ _ rb') as hv.
    destruct a; discriminate hc || discriminate hv.
  - exfalso. subst f. head_absurd.
  - exfalso. subst f.
    destruct (normal_derivation_step_fix _ rg' _ _ _ _ _ eq_refl eu) as [hlt _]. lia.
  - exfalso. unfold is_constructor in hc'.
    rw map_app /= -(length_map aa_arg args') nth_error_snoc_eq in hc'.
    pose proof (step_not_value_former _ _ _ rb) as hv.
    destruct a; discriminate hc' || discriminate hv.
  - right. exists f, b. split; [exact ex|].
    rw (weak_head_step_unique wfΣ _ _ _ _ rb' rb) in ey. exact ey.
Qed.
Lemma application_whnf_ne {Γ na sa sb A B f a} :
  whnf Σ Γ (tApp na sa sb A B f a) -> whne Σ Γ (tApp na sa sb A B f a).
Proof. intro h. unfold whnf in h. depelim h. exact h. Qed.

(** Compare existing traces, without constructing a new typed fixpoint
    contraction. Equal endpoints use determinism; application endpoints
    that are weak-head normal are neutral. *)
Lemma application_reductions_pair_aux {j} (h : certified_derivation Σ j) :
  match j return Type with
  | nj_red Γ t X =>
      forall na sa sb A B f a na' sa' sb' A' B' Y,
      t = tApp na sa sb A B f a -> whnf Σ Γ X ->
      whred Σ Γ (tApp na' sa' sb' A' B' f a) Y -> whnf Σ Γ Y ->
      (X = Y) + (whne Σ Γ X × whne Σ Γ Y)
  | _ => unit
  end.
Proof.
  induction h; try exact tt.
  - intros na sa sb A B f a na' sa' sb' A' B' Y et hX rY hY. subst t.
    pose proof (hw := whnf_app_annot (na' := na') (sa' := sa') (sb' := sb')
      (A' := A') (B' := B') hX).
    pose proof (ey := whred_from_whnf wfΣ hNorm hInj rY hw). subst Y.
    right. split; apply application_whnf_ne; assumption.
  - intros na sa sb A B f a na' sa' sb' A' B' Y et hX rY hY. subst t.
    unfold whred in rY. depelim rY.
    + exfalso.
      pose proof (hw := whnf_app_annot (na' := na) (sa' := sa) (sb' := sb)
        (A' := A) (B' := B) hY).
      exact (deep_whnf_nostep wfΣ hNorm hInj hw h1).
    + destruct (application_steps_pair h1 rY1) as [euv|[g [b [eu ev]]]].
      * left. subst u.
        eapply red_whnf_unique_local; [exact wfΣ|exact h2| |exact rY2|].
        -- intros w hw. exact (deep_whnf_nostep wfΣ hNorm hInj hX hw).
        -- intros w hw. exact (deep_whnf_nostep wfΣ hNorm hInj hY hw).
      * subst u u0.
        exact (IHh2 na sa sb A B g b na' sa' sb' A' B' _ eq_refl hX rY2 hY).
Qed.

Lemma application_same_subterms_complete (hretype : @DeepNormalRetype cf Σ)
    {Γ na sa sb A B na' sa' sb' A' B' f a T} :
  cumulSpec0 typing Σ Γ Conv (tApp na sa sb A B f a) (tApp na' sa' sb' A' B' f a) T ->
  ComparisonCompleteAt (Σ := Σ) Γ (tApp na sa sb A B f a) (tApp na' sa' sb' A' B' f a) T.
Proof.
  intros hc n m nA mA s s' hn hm.
  pose proof (hA := deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ hn)).
  pose proof (hA' := deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ hm)).
  pose proof (eprop := sort_is_prop_unique wfΣ hNorm hInj hA hA').
  destruct (Sort.is_prop s) eqn:hp.
  - exact (complete_proof_case wfΣ hNorm hInj hp (eq_sym eprop) hn hm).
  - destruct (deep_normal_reduction_certificate hn hp)
      as [A1 [X [[hrA hrt] hw]]].
    destruct (deep_normal_reduction_certificate hm (eq_sym eprop))
      as [A2 [Y [[hrA2 hrt2] hw2]]].
    pose proof (eA := normal_derivation_determinism wfΣ hNorm hInj _ hrA
      A2 s' hrA2). subst A2.
    destruct (deep_red_term_parts hrt) as [rX hX].
    destruct (deep_red_term_parts hrt2) as [rY hY].
    destruct (application_reductions_pair_aux rX na sa sb A B f a na' sa' sb' A' B' Y
      eq_refl hX rY hY) as [eXY|[hXne hYne]].
    + subst Y.
      exact ((normal_derivation_determinism wfΣ hNorm hInj _ hw).1
        _ _ _ hw2).1.
    + exact (complete_of_whne_at_reducts hretype
        hc hrt hrt2 hw hw2 hXne hYne).
Qed.

(** Declarative application congruence supplies conversion of the nodes.
    Trace comparison then proves annotation invariance independently of the
    application completeness rule and substitution transport. *)
Lemma deep_normal_app_annot (hretype : @DeepNormalRetype cf Σ) : @DeepNormalAppAnnot cf Σ.
Proof.
  intros Γ na na' sa sa' sb sb' A A' B B' f a T ena esa esb hcA ihA hcB ihB
    n m nA mA s s' hn hm.
  pose proof (ht := deep_normal_soundness Σ _ _ _ _ _ _ hn).
  pose proof (ht' := deep_normal_soundness Σ _ _ _ _ _ _ hm).
  destruct (inversion_tApp ht) as [hj [hB [hf ha]]].
  destruct (inversion_tApp ht') as [hj' [hB' [hf' ha']]].
  assert (hc : cumulSpec0 typing Σ Γ Conv
    (tApp na sa sb A B f a) (tApp na' sa' sb' A' B' f a) (B{0 := a})).
  { eapply cumul_App;
      [exact ena|exact esa|exact (typing_wf_sort wfΣ (unlift_TypUniv hj'))
      |exact esb|exact (typing_wf_sort wfΣ hB')|exact hj|exact hcA|exact hcB| |].
    - apply cumul_Refl. exact hf.
    - apply cumul_Refl. exact ha. }
  exact (application_same_subterms_complete hretype
    (conversion_retype wfΣ hc ht) _ _ _ _ _ _ hn hm).
Qed.

(** The node's ANNOTATIONS are inert, for a projection.  A projection records
    its instance, its parameters and its field's sort, and its normal form
    records all three; the two sides of the congruence carry merely comparable
    ones, while the eta expansion of a scrutinee carries the declared sort at
    the left side's instance and parameters.  This is the projection's
    analogue of [DeepNormalAppAnnot]. *)
Definition DeepNormalProjAnnot : Type :=
  forall Γ pr md id cd pd uu uu' pars pars' sr sr' x T,
    declared_projection Σ pr md id cd pd ->
    cmp_universe_instance (compare_universe Σ Conv) uu uu' ->
    cumul_ctx_inst (fun Δ t v B => cumulSpec0 typing Σ Δ Conv t v B
      × @ComparisonCompleteAt cf Σ Δ t v B) Γ pars pars'
      (List.rev (subst_instance uu (md.(ind_params) : context))) ->
    compare_sort Σ Conv sr sr' ->
    @ComparisonCompleteAt cf Σ Γ (tProj pr uu pars sr x)
      (tProj pr uu' pars' sr' x) T.

(** Changing the node's annotations preserves its contraction shape. The
    only possibilities are a scrutinee step, selecting a constructor field,
    and unfolding a cofixpoint in the scrutinee. *)
Lemma projection_step_shapes {Γ p u pars sr c X} :
  whred1 Σ Γ (tProj p u pars sr c) X ->
  (∑ d, whred1 Σ Γ c d × (X = tProj p u pars sr d)) +
  (∑ v aa a, (c = tConstruct p.(proj_ind) 0 v aa) ×
     (nth_error aa (p.(proj_npars) + p.(proj_arg)) = Some a) × (X = a)) +
  (∑ mf idx spine narg fn, (c = mkApps (tCoFix mf idx) spine) ×
     (unfold_cofix mf idx = Some (narg, fn)) ×
     (X = tProj p u pars sr (mkApps fn spine))).
Proof.
  intro h. unfold whred1 in h. depelim h.
  all: try solve [exfalso; head_absurd].
  all: try solve [right; do 5 eexists; repeat split; eassumption || reflexivity].
  all: try solve [left; right; do 3 eexists; repeat split; eassumption || reflexivity].
  all: try solve [left; left; eexists; split; [eassumption|reflexivity]].
Qed.
(** Two steps of differently annotated projections of the same scrutinee
    either select one common field or retain the same updated scrutinee. *)
Lemma projection_steps_pair {Γ p u pars sr v pars' sr' c X Y} :
  whred1 Σ Γ (tProj p u pars sr c) X ->
  whred1 Σ Γ (tProj p v pars' sr' c) Y ->
  (X = Y) + (∑ d, (X = tProj p u pars sr d) ×
                    (Y = tProj p v pars' sr' d)).
Proof.
  intros h h'.
  destruct (projection_step_shapes h)
    as [[[d [rd ex]]|[w [aa [a [ec [ha ex]]]]]]|[mf [idx [sp [narg [fn [ec [eu ex]]]]]]]];
  destruct (projection_step_shapes h')
    as [[[d' [rd' ey]]|[w' [aa' [a' [ec' [ha' ey]]]]]]|[mf' [idx' [sp' [narg' [fn' [ec' [eu' ey]]]]]]]].
  - right. exists d. split; [exact ex|].
    rw (weak_head_step_unique wfΣ _ _ _ _ rd' rd) in ey. exact ey.
  - exfalso. subst c. pose proof (step_not_value_former _ _ _ rd); discriminate.
  - exfalso. subst c. exact (step_not_mkApps_cofix _ _ _ _ _ rd).
  - exfalso. subst c. pose proof (step_not_value_former _ _ _ rd'); discriminate.
  - left. subst c. noconf ec'. congruence.
  - exfalso. subst c. exact (mkApps_cofix_not_construct ec').
  - exfalso. subst c. exact (step_not_mkApps_cofix _ _ _ _ _ rd').
  - exfalso. subst c. exact (mkApps_cofix_not_construct (eq_sym ec')).
  - subst c. apply mkApps_notApp_inj in ec' as [eh esp];
      [|reflexivity|reflexivity].
    noconf eh. subst sp'.
    assert (efn : fn = fn') by congruence. subst fn'.
    right. eexists. split; eassumption.
Qed.

Lemma projection_whnf_whne {Γ p u pars sr c} :
  whnf Σ Γ (tProj p u pars sr c) -> whne Σ Γ c.
Proof.
  intro h. unfold whnf in h. depelim h. unfold whne in h. depelim h.
  all: try solve [exfalso; head_absurd].
  assumption.
Qed.

(** Pair complete reduction traces by induction on the left trace. Once a
    field is selected the terms coincide; otherwise both endpoints are neutral
    projections. This comparison does not build any new typed contraction. *)
Lemma projection_reductions_pair_aux {j} (h : certified_derivation Σ j) :
  match j return Type with
  | nj_red Γ t X =>
      forall p u pars sr c v pars' sr' Y,
      t = tProj p u pars sr c -> whnf Σ Γ X ->
      whred Σ Γ (tProj p v pars' sr' c) Y -> whnf Σ Γ Y ->
      (X = Y) + (whne Σ Γ X × whne Σ Γ Y)
  | _ => unit
  end.
Proof.
  induction h; try exact tt.
  - intros p u pars sr c v pars' sr' Y et hX rY hY. subst t.
    pose proof (hc := projection_whnf_whne hX).
    assert (hw : whnf Σ Γ (tProj p v pars' sr' c))
      by (apply dn_whnf_ne; apply dn_whne_proj; exact hc).
    pose proof (ey := whred_from_whnf wfΣ hNorm hInj rY hw). subst Y.
    right. split; apply dn_whne_proj; exact hc.
  - intros p u0 pars sr c v0 pars' sr' Y et hX rY hY. subst t.
    unfold whred in rY. depelim rY.
    + exfalso.
      pose proof (hc := projection_whnf_whne hY).
      eapply (deep_whnf_nostep wfΣ hNorm hInj); [|exact h1].
      apply dn_whnf_ne; apply dn_whne_proj; exact hc.
    + destruct (projection_steps_pair h1 rY1) as [euv|[d [eu ev]]].
      * left. subst u.
        eapply red_whnf_unique_local; [exact wfΣ|exact h2| |exact rY2|].
        -- intros w hw. exact (deep_whnf_nostep wfΣ hNorm hInj hX hw).
        -- intros w hw. exact (deep_whnf_nostep wfΣ hNorm hInj hY hw).
      * subst u u1.
        exact (IHh2 p u0 pars sr d v0 pars' sr' _ eq_refl hX rY2 hY).
Qed.

(** Equal endpoints compare by uniqueness. Neutral endpoints compare by
    [complete_of_whne_at_reducts], which is independent of [rule_Proj]. *)
Lemma projection_same_scrutinee_complete (hretype : @DeepNormalRetype cf Σ)
    {Γ p u pars sr v pars' sr' c T} :
  cumulSpec0 typing Σ Γ Conv (tProj p u pars sr c) (tProj p v pars' sr' c) T ->
  ComparisonCompleteAt (Σ := Σ) Γ (tProj p u pars sr c) (tProj p v pars' sr' c) T.
Proof.
  intros hc n m nA mA s s' hn hm.
  pose proof (hA := deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ hn)).
  pose proof (hA' := deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ hm)).
  pose proof (eprop := sort_is_prop_unique wfΣ hNorm hInj hA hA').
  destruct (Sort.is_prop s) eqn:hp.
  - exact (complete_proof_case wfΣ hNorm hInj hp (eq_sym eprop) hn hm).
  - destruct (deep_normal_reduction_certificate hn hp)
      as [A1 [X [[hrA hrt] hw]]].
    destruct (deep_normal_reduction_certificate hm (eq_sym eprop))
      as [A2 [Y [[hrA2 hrt2] hw2]]].
    pose proof (eA := normal_derivation_determinism wfΣ hNorm hInj _ hrA
      A2 s' hrA2). subst A2.
    destruct (deep_red_term_parts hrt) as [rX hX].
    destruct (deep_red_term_parts hrt2) as [rY hY].
    destruct (projection_reductions_pair_aux rX p u pars sr c v pars' sr' Y
      eq_refl hX rY hY) as [eXY|[hXne hYne]].
    + subst Y.
      exact ((normal_derivation_determinism wfΣ hNorm hInj _ hw).1
        _ _ _ hw2).1.
    + exact (complete_of_whne_at_reducts hretype
        hc hrt hrt2 hw hw2 hXne hYne).
Qed.

(** Annotation invariance follows by constructing the node's declarative
    annotation comparison and applying the trace comparison above. Parameter
    completeness is unnecessary here: the supplied semantic comparisons suffice. *)
Lemma deep_normal_proj_annot (hretype : @DeepNormalRetype cf Σ) :
  DeepNormalProjAnnot.
Proof.
  intros Γ pr md id cd pd u v pars pars' sr sr' x T hd hu hpars hs.
  intros n m nA mA s s' hn hm.
  pose proof (ht := deep_normal_soundness Σ _ _ _ _ _ _ hn).
  pose proof (ht' := deep_normal_soundness Σ _ _ _ _ _ _ hm).
  destruct (PCUICAnnotatedProjection.annotated_projection_inversion ht)
    as [md0 [id0 [cd0 [pd0 [hd0 [cu [hx [hlen [hi [hsort [hcompat hr]]]]]]]]]]].
  destruct (PCUICAnnotatedProjection.annotated_projection_inversion ht')
    as [md1 [id1 [cd1 [pd1 [hd1 [cv [hx' [hlen' [hi' [hsort' [hcompat' hr']]]]]]]]]]].
  pose proof hd as hg. pose proof hd0 as hg0. pose proof hd1 as hg1.
  unshelve eapply declared_projection_to_gen in hg, hg0, hg1; tea.
  destruct (declared_projection_inj hg hg0) as [emd0 [eid0 [ecd0 epd0]]].
  destruct (declared_projection_inj hg hg1) as [emd1 [eid1 [ecd1 epd1]]].
  subst md0 id0 cd0 pd0 md1 id1 cd1 pd1.
  pose proof (hplain := cumul_ctx_inst_impl
    (cumul' := fun Δ t v B => cumulSpec0 typing Σ Δ Conv t v B)
    hpars (fun t v B h => fst h)).
  assert (hconv : cumulSpec0 typing Σ Γ Conv
    (tProj pr u pars sr x) (tProj pr v pars' sr' x)
    (subst0 (x :: List.rev pars) pd.(proj_type)@[u])).
  { eapply cumul_Proj; try eassumption.
    - exact (typing_wf_sort wfΣ hsort').
    - apply cumul_Refl. exact hx. }
  exact (projection_same_scrutinee_complete hretype
    (conversion_retype wfΣ hconv ht) _ _ _ _ _ _ hn hm).
Qed.

(** The projection congruence.  Both scrutinees are normalized at the LEFT
    scrutinee's type, which is a record type, so both forms are eta-expanded
    and the scrutinees' induction hypothesis compares the two expansions
    position by position.  At the position this projection sits in, the two
    arguments ARE the two projection nodes of the scrutinees' weak-head
    normal forms, so the comparison of the forms read there is the comparison
    the congruence asks for, up to the node's own annotations and up to the
    type each form is read at. *)
Lemma rule_Proj (hretype : @DeepNormalRetype cf Σ) :
  forall Γ pr c c' u u' md id cd pd args args' s s',
    declared_projection Σ pr md id cd pd ->
    compare_sort Σ Conv s s' -> wf_sort Σ s' ->
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    consistent_instance_ext Σ md.(ind_universes) u ->
    consistent_instance_ext Σ md.(ind_universes) u' ->
    #|args| = ind_npars md ->
    typing Σ Γ (subst0 (c :: List.rev args) pd.(proj_type)@[u]) (tSort s) ->
    cumul_ctx_inst (fun Δ t v B => cumulSpec0 typing Σ Δ Conv t v B
      × @ComparisonCompleteAt cf Σ Δ t v B) Γ args args'
      (List.rev (subst_instance u (md.(ind_params) : context))) ->
    cumulSpec0 typing Σ Γ Conv c c' (tInd pr.(proj_ind) u args) ->
    @ComparisonCompleteAt cf Σ Γ c c' (tInd pr.(proj_ind) u args) ->
    compare_sort Σ Conv (subst_instance_sort u pd.(proj_sort)) s ->
    @ComparisonCompleteAt cf Σ Γ (tProj pr u args s c)
      (tProj pr u' args' s' c')
      (subst0 (c :: List.rev args) pd.(proj_type)@[u]).
Proof.
  pose proof (hannot := deep_normal_proj_annot hretype).
  intros Γ pr c c' u u' md id cd pd args args' s s'
    hd esort wfs' einst cons0 cons1 hlen htype hpars hcc ihc esortp.
  intros n m nA mA s0 s1 hn hm.
  pose proof (hTS := deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ hn)).
  pose proof (hTS' := deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ hm)).
  pose proof (eprop := sort_is_prop_unique wfΣ hNorm hInj hTS hTS').
  destruct (Sort.is_prop s0) eqn:hp.
  { exact (complete_proof_case wfΣ hNorm hInj hp (eq_sym eprop) hn hm). }
  (* the block's data *)
  pose proof (heta := declared_projection_eta_record hd).
  pose proof (hdi := proj1 (proj1 hd)).
  pose proof (hk := proj1 (proj2 hd)).
  pose proof (hnp := proj2 (proj2 hd)).
  assert (eproj : mkProjection pr.(proj_ind) md.(ind_npars) pr.(proj_arg) = pr)
    by (rw hnp; destruct pr; reflexivity).
  (* both scrutinees at the left scrutinee's type, and that type's walk *)
  destruct (cumul_typing wfΣ Γ Conv c c' _ hcc) as [hc hc'].
  destruct (PCUICAnnotatedTypingBoundary.annotated_typing_boundary hc)
    as [sind hsind].
  destruct (inversion_tInd hsind) as [md2 [id2 [hwfl [hdi2 [hcons2 hinst]]]]].
  pose proof (hg1 := hdi). pose proof (hg2 := hdi2).
  unshelve eapply declared_inductive_to_gen in hg1, hg2; tea.
  destruct (declared_inductive_inj hg1 hg2) as [emd eid]. subst md2 id2.
  (* the same walk, with the record's empty indices removed *)
  pose proof (hinstp := hinst).
  rw /ind_telescope (eta_record_no_indices heta) in hinstp.
  (* the propositional case of the SCRUTINEE is vacuous *)
  destruct (Sort.is_prop sind) eqn:hpi.
  { exfalso.
    pose proof (hind := type_Ind Σ Γ pr.(proj_ind) u args md id hwfl hdi2
      hcons2 hinst).
    pose proof (eprop2 := sort_is_prop_unique wfΣ hNorm hInj hind hsind).
    rw is_prop_subst_instance hpi in eprop2.
    pose proof (hfp := declared_projection_prop_sort hd eprop2).
    pose proof (eprop3 := compare_sort_is_prop Conv _ _ esortp).
    rw is_prop_subst_instance hfp in eprop3.
    pose proof (eprop4 := sort_is_prop_unique wfΣ hNorm hInj hTS htype).
    rw hp -eprop3 in eprop4. discriminate eprop4. }
  (* normalize both scrutinees there *)
  destruct (deep_type_normalization_in hc hsind) as [nT0 [n0 hn0]].
  destruct (deep_type_normalization_in hc' hsind) as [nT1 [n1 hn1]].
  pose proof (eforms := ihc n0 n1 nT0 nT1 _ _ hn0 hn1).
  (* each reduces to a weak-head normal form, at the type itself *)
  destruct (deep_normal_reduction_certificate hn0 hpi)
    as [A1 [c1 [[hrA hrt] hw]]].
  destruct (deep_normal_reduction_certificate hn1 hpi)
    as [A2 [c1' [[hrA2 hrt2] hw2]]].
  pose proof (eA1 := whred_from_whnf wfΣ hNorm hInj
    (fst (deep_red_type_parts hrA)) (dn_whnf_ind Σ Γ pr.(proj_ind) u args)).
  subst A1.
  pose proof (eA2 := whred_from_whnf wfΣ hNorm hInj
    (fst (deep_red_type_parts hrA2)) (dn_whnf_ind Σ Γ pr.(proj_ind) u args)).
  subst A2.
  (* both forms are eta-expanded, and the two walks compare *)
  destruct (normal_whnf_record_form hdi heta hw) as [cd0 [nargs [[ec0 en0] hargs]]].
  destruct (normal_whnf_record_form hdi heta hw2) as [cd1 [nargs' [[ec1 en1] hargs']]].
  subst n0 n1.
  destruct (normal_form_eqb_construct_index eforms) as [_ [_ eargs]].
  pose proof (epos := @nth_error_record_projection pr.(proj_ind) md id u args c1
    pr.(proj_arg) pd hlen hk).
  pose proof (epos' := @nth_error_record_projection pr.(proj_ind) md id u args c1'
    pr.(proj_arg) pd hlen hk).
  rw eproj in epos. rw eproj in epos'.
  destruct (deep_args_nth (md.(ind_npars) + pr.(proj_arg)) _ _ _ _ _ _ _ _
    hargs hargs' eargs epos epos')
    as [nn [mm [AA [AA' [nnA [mmA [ss0 [ss1 [hdn [hdm ecmp]]]]]]]]]].
  (* the scrutinees' reductions, and their soundness *)
  pose proof (sc := normal_derivation_atom_sound wfΣ _ hrt).
  pose proof (sc' := normal_derivation_atom_sound wfΣ _ hrt2).
  destruct (cumul_typing wfΣ Γ Conv c c1 _ (snd sc)) as [_ hc1].
  destruct (cumul_typing wfΣ Γ Conv c' c1' _ (snd sc')) as [_ hc1'].
  (* the three conversions that type the intermediate nodes at the goal's
     type: the conclusion of [cumul_Proj] is at the LEFT node's type *)
  assert (hccl : is_closed_context Γ)
    by exact (wf_local_closed_context (typing_wf_local hc)).
  pose proof (hsort0 := PCUICAnnotatedProjection.declared_projection_sorting hd hc hlen hinstp).
  pose proof (wfd := typing_wf_sort wfΣ hsort0).
  assert (hrefl : cumul_ctx_inst (fun Δ t v B => cumulSpec0 typing Σ Δ Conv t v B
      × @ComparisonCompleteAt cf Σ Δ t v B) Γ args args
      (List.rev (subst_instance u (md.(ind_params) : context))))
    by exact (cumul_ctx_inst_refl_complete hinstp).
  pose proof (hplain := cumul_ctx_inst_impl
    (cumul' := fun Δ t v B => cumulSpec0 typing Σ Δ Conv t v B)
    hrefl (fun t v B h => fst h)).
  pose proof (hplain' := cumul_ctx_inst_impl
    (cumul' := fun Δ t v B => cumulSpec0 typing Σ Δ Conv t v B)
    hpars (fun t v B h => fst h)).
  (* [W] is the goal's left node with the DECLARED sort *)
  assert (convW1 : cumulSpec0 typing Σ Γ Conv
      (tProj pr u args (subst_instance_sort u pd.(proj_sort)) c)
      (tProj pr u args (subst_instance_sort u pd.(proj_sort)) c1)
      (subst0 (c :: List.rev args) pd.(proj_type)@[u])).
  { eapply cumul_Proj; try eassumption.
    all: try solve [apply compare_sort_refl].
    all: try solve [reflexivity].
    all: try solve [exact (snd sc)].
    all: try solve [eapply cumul_Trans; [exact hccl|exact hcc|exact (snd sc')]]. }
  assert (convV : cumulSpec0 typing Σ Γ Conv
      (tProj pr u args (subst_instance_sort u pd.(proj_sort)) c)
      (tProj pr u args (subst_instance_sort u pd.(proj_sort)) c')
      (subst0 (c :: List.rev args) pd.(proj_type)@[u])).
  { eapply cumul_Proj; try eassumption.
    all: try solve [apply compare_sort_refl].
    all: try solve [reflexivity].
    all: try solve [exact (snd sc)].
    all: try solve [eapply cumul_Trans; [exact hccl|exact hcc|exact (snd sc')]]. }
  assert (convV1 : cumulSpec0 typing Σ Γ Conv
      (tProj pr u args (subst_instance_sort u pd.(proj_sort)) c)
      (tProj pr u args (subst_instance_sort u pd.(proj_sort)) c1')
      (subst0 (c :: List.rev args) pd.(proj_type)@[u])).
  { eapply cumul_Proj; try eassumption.
    all: try solve [apply compare_sort_refl].
    all: try solve [reflexivity].
    all: try solve [exact (snd sc)].
    all: try solve [eapply cumul_Trans; [exact hccl|exact hcc|exact (snd sc')]]. }
  destruct (cumul_typing wfΣ Γ Conv _ _ _ convW1) as [hWt hW1t].
  destruct (cumul_typing wfΣ Γ Conv _ _ _ convV) as [_ hVt].
  destruct (cumul_typing wfΣ Γ Conv _ _ _ convV1) as [_ hV1t].
  (* normalize the four intermediate nodes at the goal's type *)
  destruct (deep_type_normalization_in hWt hTS) as [nWA [nW hnW]].
  destruct (deep_type_normalization_in hW1t hTS) as [nW1A [nW1 hnW1]].
  destruct (deep_type_normalization_in hVt hTS) as [nVA [nV hnV]].
  destruct (deep_type_normalization_in hV1t hTS) as [nV1A [nV1 hnV1]].
  (* the left chain *)
  pose proof (eL1 := hannot Γ pr md id cd pd u u args args s
    (subst_instance_sort u pd.(proj_sort)) c _ hd
    (cmp_universe_instance_refl _ _ _) hrefl
    (compare_sort_sym' esortp) n nW nA nWA s0 _ hn hnW).
  pose proof (eL2 := deep_normal_whred_form wfΣ hNorm hInj
    (whred_proj (fst (deep_red_term_parts hrt))) hnW hnW1).
  destruct (typing_unique_path wfΣ Γ _ _ _ hW1t
    (deep_normal_soundness Σ _ _ _ _ _ _ hdn)) as [chL chLs].
  pose proof (eL3 := deep_normal_retype_path hretype chL chLs
    nW1 nn nW1A nnA _ _ hnW1 hdn).
  (* the right chain *)
  pose proof (eR1 := hannot Γ pr md id cd pd u u' args args'
    (subst_instance_sort u pd.(proj_sort)) s' c' _ hd einst hpars
    (compare_sort_trans _ _ _ _ _ esortp esort) nV m nVA mA _ s1 hnV hm).
  pose proof (eR2 := deep_normal_whred_form wfΣ hNorm hInj
    (whred_proj (fst (deep_red_term_parts hrt2))) hnV hnV1).
  destruct (typing_unique_path wfΣ Γ _ _ _ hV1t
    (deep_normal_soundness Σ _ _ _ _ _ _ hdm)) as [chR chRs].
  pose proof (eR3 := deep_normal_retype_path hretype chR chRs
    nV1 mm nV1A mmA _ _ hnV1 hdm).
  (* and the chain closes *)
  eapply normal_form_eqb_trans; [exact eL1|].
  eapply normal_form_eqb_trans; [exact eL2|].
  eapply normal_form_eqb_trans; [exact eL3|].
  eapply normal_form_eqb_trans; [exact ecmp|].
  eapply normal_form_eqb_trans; [exact (normal_form_eqb_sym Σ _ _ eR3)|].
  eapply normal_form_eqb_trans; [exact (normal_form_eqb_sym Σ _ _ eR2)|].
  exact eR1.
Qed.

End NeutralForm.

(** The case congruence wired in, leaving seven of the twelve as
    parameters. *)
Section CaseWiring.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ) (hne : Property2 Σ).

Definition comparison_complete_seven
    (hmove : @DeepTypeVassMove cf Σ) (hretype : @DeepNormalRetype cf Σ)
    (hsubst : @DeepNormalSubst cf Σ) (hannot : @DeepNormalAppAnnot cf Σ)
    (hiota : @DeepCaseIota cf Σ) (hirrel : @DeepCaseIrrel cf Σ)
    Xind Xconstruct Xconst Xproj Xfix Xcofix Xetarecord :=
  comparison_complete_eight wfΣ hNorm hInj hmove hretype hsubst hannot
    Xind Xconstruct Xconst
    (rule_Case wfΣ hNorm hInj hne hretype hiota hirrel)
    Xproj Xfix Xcofix Xetarecord.

End CaseWiring.

(** The projection congruence wired in, with annotation invariance proved
    and six congruences remaining as parameters. *)
Section ProjectionWiring.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ) (hne : Property2 Σ).

Definition comparison_complete_six
    (hmove : @DeepTypeVassMove cf Σ) (hretype : @DeepNormalRetype cf Σ)
    (hsubst : @DeepNormalSubst cf Σ) (hannot : @DeepNormalAppAnnot cf Σ)
    (hiota : @DeepCaseIota cf Σ) (hirrel : @DeepCaseIrrel cf Σ)
    Xind Xconstruct Xconst Xfix Xcofix Xetarecord :=
  comparison_complete_seven wfΣ hNorm hInj hne hmove hretype hsubst hannot
    hiota hirrel Xind Xconstruct Xconst
    (rule_Proj wfΣ hNorm hInj hne hretype)
    Xfix Xcofix Xetarecord.

End ProjectionWiring.

(** Argument comparisons remain valid when the two walks assign different
    types to their arguments.  Retyping uses typing uniqueness paths; the
    induction hypotheses are always applied at their original types. *)
Section ArgumentComparisonCompleteness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ).

Lemma comparison_complete_at_types (hretype : @DeepNormalRetype cf Σ)
    {Γ a b T A B n m nA nB s s'} :
  cumulSpec0 typing Σ Γ Conv a b T ->
  @ComparisonCompleteAt cf Σ Γ a b T ->
  deep_normal Σ Γ a n A nA s -> deep_normal Σ Γ b m B nB s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros hc ih ha hb.
  destruct (cumul_typing wfΣ Γ Conv a b T hc) as [hat hbt].
  destruct (PCUICAnnotatedTypingBoundary.annotated_typing_boundary hat)
    as [r hT].
  destruct (@deep_type_normalization_in cf Σ hNorm Γ a T r hat hT)
    as [nT [na hna]].
  destruct (@deep_type_normalization_in cf Σ hNorm Γ b T r hbt hT)
    as [mT [nb hnb]].
  destruct (typing_unique_path wfΣ Γ a A T
    (normal_derivation_typing Σ _ ha) hat) as [ca hca].
  destruct (typing_unique_path wfΣ Γ b T B hbt
    (normal_derivation_typing Σ _ hb)) as [cb hcb].
  eapply normal_form_eqb_trans.
  - exact (deep_normal_retype_path wfΣ hNorm hInj hretype ca hca
      _ _ _ _ _ _ ha hna).
  - eapply normal_form_eqb_trans.
    + exact (ih _ _ _ _ _ _ hna hnb).
    + exact (deep_normal_retype_path wfΣ hNorm hInj hretype cb hcb
        _ _ _ _ _ _ hnb hb).
Qed.

Definition complete_arg_pair Γ a b : Type :=
  ∑ T, cumulSpec0 typing Σ Γ Conv a b T ×
    @ComparisonCompleteAt cf Σ Γ a b T.

Lemma args_complete (hretype : @DeepNormalRetype cf Σ)
    (Γ : context) (Ξ : context) :
  forall Δ ss ss' args args' n m,
    wf_local Σ Γ ->
    conv_subslet (Σ := Σ) Γ ss ss' Δ ->
    wf_tele Σ (Γ ,,, Δ) Ξ ->
    All2 (complete_arg_pair Γ) args args' ->
    deep_args Σ Γ args (subst_telescope ss 0 Ξ) n ->
    deep_args Σ Γ args' (subst_telescope ss' 0 Ξ) m ->
    normal_form_eqb Σ n m = true.
Proof.
  induction Ξ as [|d Ξ ih]; intros Δ ss ss' args args' n m hwG hss hwt hall hl hr.
  - rw /subst_telescope /= in hl, hr. depelim hl. depelim hr. reflexivity.
  - depelim hwt.
    + rw (subst_telescope_cons ss 0 (vass na s A) Ξ) in hl.
      rw (subst_telescope_cons ss' 0 (vass na s A) Ξ) in hr.
      cbn [map_decl decl_name decl_sort decl_body decl_type] in hl, hr.
      depelim hl. depelim hr. depelim hall.
      destruct c as [T [hc hic]].
      pose proof (eh := comparison_complete_at_types hretype hc hic hl2 hr2).
      rw (subst_telescope_cons_subst ss a Ξ) in hl3.
      rw (subst_telescope_cons_subst ss' a0 Ξ) in hr3.
      pose proof (hat := normal_derivation_typing Σ _ hl2).
      pose proof (hbt := normal_derivation_typing Σ _ hr2).
      assert (hss2 : conv_subslet (Σ := Σ) Γ (a :: ss) (a0 :: ss')
        (Δ ,, vass na s A)).
      { eapply conv_subslet_ass; [exact hss|exact hat|exact hbt|].
        exact (conversion_retype wfΣ hc hat). }
      cbn [normal_form_eqb]. rw eh.
      exact (ih (Δ ,, vass na s A) (a :: ss) (a0 :: ss') _ _ _ _
        hwG hss2 hwt hall hl3 hr3).
    + rw (subst_telescope_cons ss 0 (vdef na s b A) Ξ) in hl.
      rw (subst_telescope_cons ss' 0 (vdef na s b A) Ξ) in hr.
      cbn [map_decl decl_name decl_sort decl_body decl_type] in hl, hr.
      depelim hl. depelim hr.
      rw (subst_telescope_cons_subst ss (subst0 ss b) Ξ) in hl.
      rw (subst_telescope_cons_subst ss' (subst0 ss' b) Ξ) in hr.
      pose proof (hconvA := typing_subst_congr_list hwG hss t0).
      pose proof (hconvb := typing_subst_congr_list hwG hss t).
      pose proof (hbl := (cumul_typing wfΣ Γ Conv _ _ _ hconvb).1).
      pose proof (hbr := (cumul_typing wfΣ Γ Conv _ _ _ hconvb).2).
      pose proof (hA' := (cumul_typing wfΣ Γ Conv _ _ _ hconvA).2).
      assert (hss2 : conv_subslet (Σ := Σ) Γ
        (subst0 ss b :: ss) (subst0 ss' b :: ss') (Δ ,, vdef na s b A)).
      { eapply conv_subslet_def; [exact hss|exact hbl| |exact hconvb].
        exact (type_Cumul Σ Γ _ _ _ s hbr hA' hconvA). }
      exact (ih (Δ ,, vdef na s b A) _ _ _ _ _ _ hwG hss2 hwt hall hl hr).
Qed.
Lemma complete_arg_pairs_of_ctx_inst {Γ args args' Ξ} :
  cumul_ctx_inst (fun Δ a b T => cumulSpec0 typing Σ Δ Conv a b T ×
    @ComparisonCompleteAt cf Σ Δ a b T) Γ args args' Ξ ->
  All2 (complete_arg_pair Γ) args args'.
Proof.
  induction 1.
  - constructor.
  - constructor; [eexists; eassumption|assumption].
  - assumption.
Qed.
End ArgumentComparisonCompleteness.

(** Record eta completeness.  Projecting an eta expansion contracts to the
    original projection.  The argument walks therefore compare by reduction
    invariance, including their dependent field types. *)
Section RecordEtaCompleteness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ).

Lemma record_eta_projection_step {Γ ind md id cd u pars x pd k s}
    (hd : declared_constructor Σ (ind, 0) md id cd)
    (heta : eta_record id = true)
    (hu : consistent_instance_ext Σ md.(ind_universes) u)
    (hx : typing Σ Γ x (tInd ind u pars))
    (hs : typing Σ Γ (tInd ind u pars) (tSort s))
    (hlen : #|pars| = md.(ind_npars))
    (hip : ctx_inst (typing Σ) Γ pars (List.rev md.(ind_params)@[u]))
    (hk : nth_error id.(ind_projs) k = Some pd) :
  ∑ T, cumulSpec0 typing Σ Γ Conv
    (tProj (mkProjection ind md.(ind_npars) k) u pars
      (subst_instance_sort u pd.(proj_sort)) (record_eta ind md id cd u pars x))
    (tProj (mkProjection ind md.(ind_npars) k) u pars
      (subst_instance_sort u pd.(proj_sort)) x) T ×
    whred1 Σ Γ
    (tProj (mkProjection ind md.(ind_npars) k) u pars
      (subst_instance_sort u pd.(proj_sort)) (record_eta ind md id cd u pars x))
    (tProj (mkProjection ind md.(ind_npars) k) u pars
      (subst_instance_sort u pd.(proj_sort)) x).
Proof.
  pose proof (hw := PCUICAnnotatedProjection.record_eta_instantiation
    (wfΣ := wfΣ) hd heta hu hx hlen hip).
  pose proof (he := typing_record_eta wfΣ hd heta hs hw).
  assert (hdp : declared_projection Σ (mkProjection ind md.(ind_npars) k) md id cd pd)
    by exact (conj hd (conj hk eq_refl)).
  pose proof (ht := PCUICAnnotatedProjection.declared_projection_typing
    (wfΣ := wfΣ) hdp he hlen hip).
  pose proof (en := @nth_error_record_projection ind md id u pars x k pd hlen hk).
  assert (ha : typing Σ Γ
    (tProj (mkProjection ind md.(ind_npars) k) u pars
      (subst_instance_sort u pd.(proj_sort)) x)
    (subst0 (record_eta ind md id cd u pars x :: List.rev pars) pd.(proj_type)@[u])).
  { eapply (PCUICComputationalNormalSound.ComputationalSoundness.projected_field_retyping
      wfΣ hInj Γ (mkProjection ind md.(ind_npars) k) u pars
      (subst_instance_sort u pd.(proj_sort))
      (pars ++ record_projections ind md id u pars x) u _ en
      (normal_form_eqb_refl Σ _) _ ht). }
  assert (hnode : cstr_node_type ind md cd u
      (pars ++ record_projections ind md id u pars x) = tInd ind u pars).
  { pose proof (hi := PCUICIrrelevantIota.declared_constructor_indices_length (wfΣ := wfΣ) hd).
    rw (eta_record_no_indices heta) /= in hi.
    apply length_zero_iff_nil in hi.
    rw /cstr_node_type /cstr_node_indices hi /= app_nil_r.
    rw firstn_app_left; [symmetry; rw -(declared_minductive_ind_npars (proj1 (proj1 hd))); exact hlen|reflexivity]. }
  eexists. split.
  - eapply cumul_proj; [exact ht|exact ha|exact en|exact hdp|exact hw|exact hnode].
  - eapply dn_proj; [exact ht|exact ha|exact en|exact hdp|exact hw|exact hnode].
Qed.
Lemma record_eta_projection_pairs {Γ ind md id cd u pars x w s}
    (hd : declared_constructor Σ (ind, 0) md id cd)
    (heta : eta_record id = true)
    (hu : consistent_instance_ext Σ md.(ind_universes) u)
    (hx : typing Σ Γ x (tInd ind u pars))
    (hs : typing Σ Γ (tInd ind u pars) (tSort s))
    (hlen : #|pars| = md.(ind_npars))
    (hip : ctx_inst (typing Σ) Γ pars (List.rev md.(ind_params)@[u]))
    (rc : whred Σ Γ x w)
    (hcw : cumulSpec0 typing Σ Γ Conv x w (tInd ind u pars)) :
  All2 (@complete_arg_pair cf Σ Γ)
    (pars ++ record_projections ind md id u pars (record_eta ind md id cd u pars x))
    (pars ++ record_projections ind md id u pars w).
Proof.
  apply All2_app.
  - exact (complete_arg_pairs_of_ctx_inst
      (cumul_ctx_inst_refl_complete wfΣ hNorm hInj hip)).
  - rw /record_projections. apply all2_mapi_nth.
    intros k pd hk.
    destruct (record_eta_projection_step hd heta hu hx hs hlen hip hk)
      as [T [hc1 hr1]].
    pose proof (hc2 := record_projection_conv wfΣ hd hk hlen hip hu hx hcw).
    pose proof (hc2' := conversion_retype wfΣ hc2
      (cumul_typing wfΣ Γ Conv _ _ T hc1).2).
    exists T. split.
    + eapply cumul_Trans; [exact (wf_local_closed_context (typing_wf_local hx))
      |exact hc1|exact hc2'].
    + intros n m nA mA sA sB hn hm.
      exact (deep_normal_whred_form wfΣ hNorm hInj
        (dn_red_step Σ Γ _ _ _ hr1 (whred_proj rc)) hn hm).
Qed.

Lemma comparison_complete_record_eta (hretype : @DeepNormalRetype cf Σ)
    {Γ ind md id cd u pars x}
    (hd : declared_constructor Σ (ind, 0) md id cd)
    (heta : eta_record id = true)
    (hx : typing Σ Γ x (tInd ind u pars)) :
  @ComparisonCompleteAt cf Σ Γ x (record_eta ind md id cd u pars x)
    (tInd ind u pars).
Proof.
  intros n m nA mA s s' hn hm.
  pose proof (hs := deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ hn)).
  pose proof (hs' := deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ hm)).
  destruct (Sort.is_prop s) eqn:hp.
  { assert (hp' : Sort.is_prop s' = true).
    { rw -(sort_is_prop_unique wfΣ hNorm hInj hs hs'). exact hp. }
    exact (complete_proof_case wfΣ hNorm hInj hp hp' hn hm). }
  pose proof (hp' := sort_is_prop_unique wfΣ hNorm hInj hs' hs).
  rw hp in hp'.
  destruct (deep_normal_reduction_certificate hn hp)
    as [A1 [w [[hrA hrt] hw]]].
  destruct (deep_normal_reduction_certificate hm hp')
    as [A2 [z [[hrA' hrt'] hz]]].
  pose proof (ea := whred_from_whnf wfΣ hNorm hInj
    (fst (deep_red_type_parts hrA)) (dn_whnf_ind Σ Γ ind u pars)).
  subst A1.
  pose proof (ea' := whred_from_whnf wfΣ hNorm hInj
    (fst (deep_red_type_parts hrA')) (dn_whnf_ind Σ Γ ind u pars)).
  subst A2.
  pose proof (ez := whred_from_whnf wfΣ hNorm hInj
    (fst (deep_red_term_parts hrt'))
    (dn_whnf_construct Σ Γ ind 0 u (pars ++ record_projections ind md id u pars x))).
  subst z.
  destruct (normal_whnf_record_form wfΣ (proj1 hd) heta hw)
    as [cd1 [nargs [[hcd1 en] ha]]].
  destruct (normal_whnf_record_form wfΣ (proj1 hd) heta hz)
    as [cd2 [margs [[hcd2 em] hb]]].
  pose proof (hcd := proj2 hd).
  rw hcd in hcd1, hcd2. injection hcd1 as e1. injection hcd2 as e2.
  subst cd1 cd2 n m.
  destruct (inversion_tInd hs) as [md' [id' [hwΓ [hd' [hu hip]]]]].
  pose proof (hd1 := proj1 hd). pose proof (hd2 := hd').
  unshelve eapply declared_inductive_to_gen in hd1, hd2; tea.
  destruct (declared_inductive_inj hd1 hd2) as [emd eid]. subst md' id'.
  rw /ind_telescope (eta_record_no_indices heta) in hip.
  pose proof (hl0 := ctx_inst_length hip).
  rw context_assumptions_rev context_assumptions_subst_instance
    -(declared_minductive_ind_npars (proj1 (proj1 hd))) in hl0.
  pose proof (hcw := (normal_derivation_atom_sound wfΣ _ hrt).2).
  pose proof (hall := record_eta_projection_pairs hd heta hu hx hs hl0 hip
    (fst (deep_red_term_parts hrt)) hcw).
  cbn [normal_form_eqb]. rw !eqb_refl !normal_form_eqb_refl /=.
  apply normal_form_eqb_sym.
  eapply (args_complete wfΣ hNorm hInj hretype Γ
    (List.rev (cstr_telescope ind md cd u)) [] [] []).
  - exact hwΓ.
  - constructor.
  - exact (wf_tele_cstr wfΣ hwΓ hd hu).
  - exact hall.
  - rw subst_telescope_empty. exact hb.
  - rw subst_telescope_empty. exact ha.
Qed.
Lemma rule_Etarecord (hretype : @DeepNormalRetype cf Σ)
    Γ t v ind md id cd u pars :
  declared_constructor Σ (ind, 0) md id cd ->
  eta_record id = true ->
  typing Σ Γ t (tInd ind u pars) ->
  typing Σ Γ v (tInd ind u pars) ->
  cumulSpec0 typing Σ Γ Conv
    (record_eta ind md id cd u pars t) (record_eta ind md id cd u pars v)
    (tInd ind u pars) ->
  @ComparisonCompleteAt cf Σ Γ
    (record_eta ind md id cd u pars t) (record_eta ind md id cd u pars v)
    (tInd ind u pars) ->
  @ComparisonCompleteAt cf Σ Γ t v (tInd ind u pars).
Proof.
  intros hd heta ht hv hc ih n m nA mA s s' hn hm.
  pose proof (hs := deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ hn)).
  destruct (cumul_typing wfΣ Γ Conv _ _ _ hc) as [het hev].
  destruct (@deep_type_normalization_in cf Σ hNorm Γ _ _ s het hs)
    as [nEA [ne hne]].
  destruct (@deep_type_normalization_in cf Σ hNorm Γ _ _ s hev hs)
    as [mEA [me hme]].
  eapply normal_form_eqb_trans.
  - exact (comparison_complete_record_eta hretype hd heta ht
      _ _ _ _ _ _ hn hne).
  - eapply normal_form_eqb_trans.
    + exact (ih _ _ _ _ _ _ hne hme).
    + apply normal_form_eqb_sym.
      exact (comparison_complete_record_eta hretype hd heta hv
        _ _ _ _ _ _ hm hme).
Qed.
End RecordEtaCompleteness.

Section RecordEtaWiring.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ) (hne : Property2 Σ).

Definition comparison_complete_five
    (hmove : @DeepTypeVassMove cf Σ) (hretype : @DeepNormalRetype cf Σ)
    (hsubst : @DeepNormalSubst cf Σ) (hannot : @DeepNormalAppAnnot cf Σ)
    (hiota : @DeepCaseIota cf Σ) (hirrel : @DeepCaseIrrel cf Σ)
    Xind Xconstruct Xconst Xfix Xcofix :=
  comparison_complete_six wfΣ hNorm hInj hne hmove hretype hsubst hannot
    hiota hirrel Xind Xconstruct Xconst Xfix Xcofix
    (rule_Etarecord wfΣ hNorm hInj hretype).
End RecordEtaWiring.

From MetaRocq.PCUIC Require Import PCUICUnivSubst PCUICSubstitution.
From MetaRocq.PCUIC.Typing Require Import PCUICUnivInstanceCongr.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.

(** Comparing declared telescopes at related universe instances.  Definitions
    contribute their own instantiated bodies to the two substitutions. *)
Section UniverseArgumentCompleteness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ).
Context (hretype : @DeepNormalRetype cf Σ).
Context {c : kername} {decl : global_decl} {u v : Instance.t}
        (look : lookup_env Σ.1 c = Some decl)
        (cu : consistent_instance_ext Σ (universes_decl_of_decl decl) u)
        (cv : consistent_instance_ext Σ (universes_decl_of_decl decl) v)
        (hcmp : cmp_universe_instance (compare_universe Σ Conv) u v)
        {Γ : context} (wfΓ : wf_local Σ Γ).

Lemma args_instances_complete (Ξ : context) :
  forall Δ ss ss' args args' n m,
    wf_tele (Σ.1, universes_decl_of_decl decl) Δ Ξ ->
    conv_subslet2 (Σ := Σ) Γ ss ss' Δ@[u] Δ@[v] ->
    All2 (@complete_arg_pair cf Σ Γ) args args' ->
    deep_args Σ Γ args (subst_telescope ss 0 Ξ@[u]) n ->
    deep_args Σ Γ args' (subst_telescope ss' 0 Ξ@[v]) m ->
    normal_form_eqb Σ n m = true.
Proof.
  induction Ξ as [|d Ξ ih]; intros Δ ss ss' args args' n m hwt hss hall hl hr.
  - rw /subst_telescope /= in hl, hr. depelim hl. depelim hr. reflexivity.
  - depelim hwt.
    + rw subst_instance_context_cons subst_telescope_cons in hl.
      rw subst_instance_context_cons subst_telescope_cons in hr.
      cbn [map_decl decl_name decl_sort decl_body decl_type subst_instance] in hl, hr.
      depelim hl. depelim hr. depelim hall.
      destruct c0 as [T [hc hic]].
      pose proof (eh := comparison_complete_at_types wfΣ hNorm hInj hretype hc hic hl2 hr2).
      rw (subst_telescope_cons_subst ss a Ξ@[u]) in hl3.
      rw (subst_telescope_cons_subst ss' a0 Ξ@[v]) in hr3.
      pose proof (hat := normal_derivation_typing Σ _ hl2).
      pose proof (hbt := normal_derivation_typing Σ _ hr2).
      assert (hss2 : conv_subslet2 (Σ := Σ) Γ (a :: ss) (a0 :: ss')
        (Δ ,, vass na s A)@[u] (Δ ,, vass na s A)@[v]).
      { rw !subst_instance_context_cons. cbn.
        eapply conv_subslet2_ass; [exact hss|exact hat|exact hbt|].
        exact (conversion_retype wfΣ hc hat). }
      cbn [normal_form_eqb]. rw eh.
      exact (ih (Δ ,, vass na s A) (a :: ss) (a0 :: ss') _ _ _ _
        hwt hss2 hall hl3 hr3).
    + rw subst_instance_context_cons subst_telescope_cons in hl.
      rw subst_instance_context_cons subst_telescope_cons in hr.
      cbn [map_decl decl_name decl_sort decl_body decl_type subst_instance] in hl, hr.
      depelim hl. depelim hr.
      rw (subst_telescope_cons_subst ss (subst0 ss b@[u]) Ξ@[u]) in hl.
      rw (subst_telescope_cons_subst ss' (subst0 ss' b@[v]) Ξ@[v]) in hr.
      destruct (ctx_instances_cc (wfΣ := wfΣ) look (typing_wf_local t)
        cv cu ltac:(now symmetry) wfΓ) as [wv ccv].
      pose proof (hsl := conv_subslet2_left hss).
      pose proof (hsr := conv_subslet2_right hss).
      assert (cbd : cumulSpec0 typing Σ Γ Conv (subst0 ss b@[u])
        (subst0 ss' b@[v]) (subst0 ss A@[u])).
      { eapply cumul_Trans; [exact (wf_local_closed_context wfΓ)| |].
        - exact (subst_instance_conv_decl (wfΣ := wfΣ) look t cu cv hcmp wfΓ hsl).
        - exact (typing_subst_congr_list2 wfΓ wv ccv hss
            (decl_term_at_left (wfΣ := wfΣ) look t t0 cu cv hcmp wfΓ)). }
      pose proof (hbl := substitution (Δ := []) hsl
        (conv_boundary_decl_typing (wfΣ := wfΣ) look t cu wfΓ)).
      pose proof (hbr := substitution (Δ := []) hsr
        (conv_boundary_decl_typing (wfΣ := wfΣ) look t cv wfΓ)).
      assert (hss2 : conv_subslet2 (Σ := Σ) Γ
        (subst0 ss b@[u] :: ss) (subst0 ss' b@[v] :: ss')
        (Δ ,, vdef na s b A)@[u] (Δ ,, vdef na s b A)@[v]).
      { rw !subst_instance_context_cons. cbn.
        eapply conv_subslet2_def; [exact hss|exact hbl|exact hbr|exact cbd]. }
      exact (ih (Δ ,, vdef na s b A) _ _ _ _ _ _ hwt hss2 hall hl hr).
Qed.
End UniverseArgumentCompleteness.

Section InductiveCompleteness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ).

Lemma deep_type_ind_form {Γ i u args n s md id} :
  declared_inductive Σ i md id ->
  deep_type Σ Γ (tInd i u args) n s ->
  ∑ nargs, (n = nfInd i (normal_instance u) nargs) ×
    deep_args Σ Γ args (List.rev (ind_telescope md id u)) nargs.
Proof.
  intros hd hn. unfold deep_type in hn. depelim hn.
  pose proof (ea := whred_from_whnf wfΣ hNorm hInj
    (fst (deep_red_type_parts hn1)) (dn_whnf_ind Σ Γ i u args)).
  subst A'. depelim hn2.
  - pose proof (hd1 := hd). pose proof (hd2 := d).
    unshelve eapply declared_inductive_to_gen in hd1, hd2; tea.
    destruct (declared_inductive_inj hd1 hd2) as [emd eid].
    subst mdecl idecl. exists nargs. split; [reflexivity|assumption].
  - exfalso. exact (deep_whne_not_ind Σ _ _ _ _ hn2_1).
Qed.
Lemma rule_Ind (hretype : @DeepNormalRetype cf Σ)
    Γ i u v args args' md id :
  wf_local Σ Γ -> declared_inductive Σ i md id ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  consistent_instance_ext Σ md.(ind_universes) v ->
  cmp_universe_instance (compare_universe Σ Conv) u v ->
  cumul_ctx_inst (fun Δ a b T => cumulSpec0 typing Σ Δ Conv a b T ×
    @ComparisonCompleteAt cf Σ Δ a b T) Γ args args'
    (List.rev (ind_telescope md id u)) ->
  @ComparisonCompleteAt cf Σ Γ (tInd i u args) (tInd i v args')
    (tSort id.(ind_sort)@[u]).
Proof.
  intros hwΓ hd cu cv hcmp hargs n m nA mA s s' hn hm.
  destruct (deep_type_ind_form hd (deep_normal_sort_type wfΣ hn))
    as [nargs [en ha]].
  destruct (deep_type_ind_form hd (deep_normal_sort_type wfΣ hm))
    as [margs [em hb]].
  subst n m.
  pose proof (hall := complete_arg_pairs_of_ctx_inst hargs).
  cbn [normal_form_eqb]. rw eqb_refl.
  rw ((proj2 (normal_instance_eqb_spec Σ u v)) hcmp) /=.
  eapply (args_instances_complete wfΣ hNorm hInj hretype (conv_boundary_ind_lookup (wfΣ := wfΣ) hd)
    cu cv hcmp hwΓ (List.rev (md.(ind_params) ,,, id.(ind_indices))) [] [] []).
  - apply wf_tele_of_wf_local. rw List.rev_involutive app_context_nil_l.
    exact (conv_boundary_ind_telescope_decl (wfΣ := wfΣ) hd).
  - constructor.
  - exact hall.
  - rw subst_telescope_empty. rw /ind_telescope
      -subst_instance_rev in ha. exact ha.
  - rw subst_telescope_empty. rw /ind_telescope
      -subst_instance_rev in hb. exact hb.
Qed.
End InductiveCompleteness.

Section InductiveWiring.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ) (hne : Property2 Σ).

Definition comparison_complete_four
    (hmove : @DeepTypeVassMove cf Σ) (hretype : @DeepNormalRetype cf Σ)
    (hsubst : @DeepNormalSubst cf Σ) (hannot : @DeepNormalAppAnnot cf Σ)
    (hiota : @DeepCaseIota cf Σ) (hirrel : @DeepCaseIrrel cf Σ)
    Xconstruct Xconst Xfix Xcofix :=
  comparison_complete_five wfΣ hNorm hInj hne hmove hretype hsubst hannot
    hiota hirrel (rule_Ind wfΣ hNorm hInj hretype) Xconstruct Xconst Xfix Xcofix.
End InductiveWiring.

(** Constructor completeness includes eta records.  A projection of a
    constructor reads the corresponding argument form: its certified trace
    must select that argument, unless proof irrelevance already settles the
    comparison. *)
Section ConstructorCompleteness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ).

Lemma projection_constructor_step_target {Γ p u pars sr v args a Y} :
  nth_error args (p.(proj_npars) + p.(proj_arg)) = Some a ->
  whred1 Σ Γ (tProj p u pars sr (tConstruct p.(proj_ind) 0 v args)) Y ->
  Y = a.
Proof.
  intros ha h.
  destruct (projection_step_shapes h)
    as [[[d [rd ex]]|[w [aa [a0 [ec [ha0 ex]]]]]]|[mf [idx [sp [narg [fn [ec [eu ex]]]]]]]].
  - exfalso. pose proof (step_not_value_former _ _ _ rd). discriminate.
  - noconf ec. congruence.
  - exfalso. exact (mkApps_cofix_not_construct ec).
Qed.

Lemma projection_constructor_normal_form {Γ p u pars sr v args a A n nA s} :
  nth_error args (p.(proj_npars) + p.(proj_arg)) = Some a ->
  normal_form_eqb Σ (normal_instance u) (normal_instance v) = true ->
  deep_normal Σ Γ (tProj p u pars sr (tConstruct p.(proj_ind) 0 v args)) n A nA s ->
  ∑ na nAa, deep_normal Σ Γ a na A nAa s × (normal_form_eqb Σ n na = true).
Proof.
  intros ha eu hn.
  pose proof (ht := normal_derivation_typing Σ _ hn).
  pose proof (hs := deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ hn)).
  pose proof (hat := PCUICComputationalNormalSound.ComputationalSoundness.projected_field_retyping
    wfΣ hInj Γ p u pars sr args v a ha eu A ht).
  destruct (@deep_type_normalization_in cf Σ hNorm Γ a A s hat hs)
    as [nAa [na hna]].
  exists na, nAa. split; [exact hna|].
  destruct (Sort.is_prop s) eqn:hp.
  - exact (complete_proof_case wfΣ hNorm hInj hp hp hn hna).
  - destruct (deep_normal_reduction_certificate hn hp)
      as [A1 [X [[hrA hrt] hw]]].
    destruct (deep_red_term_parts hrt) as [rc hwX].
    unfold whred in rc. depelim rc.
    + exfalso. pose proof (hv := whne_not_value_former _ _
        (projection_whnf_whne hwX)). discriminate hv.
    + pose proof (ey := projection_constructor_step_target ha rc1).
      subst u0.
      exact (deep_normal_whred_form wfΣ hNorm hInj
        (dn_red_step Σ Γ _ _ _ rc1 (dn_red_refl Σ Γ a)) hn hna).
Qed.

Lemma comparison_complete_projection_constructors (hretype : @DeepNormalRetype cf Σ)
    {Γ p u pars sr v v' args args' a a' T} :
  nth_error args (p.(proj_npars) + p.(proj_arg)) = Some a ->
  nth_error args' (p.(proj_npars) + p.(proj_arg)) = Some a' ->
  normal_form_eqb Σ (normal_instance u) (normal_instance v) = true ->
  normal_form_eqb Σ (normal_instance u) (normal_instance v') = true ->
  @complete_arg_pair cf Σ Γ a a' ->
  @ComparisonCompleteAt cf Σ Γ
    (tProj p u pars sr (tConstruct p.(proj_ind) 0 v args))
    (tProj p u pars sr (tConstruct p.(proj_ind) 0 v' args')) T.
Proof.
  intros ha ha' eu eu' [B [hc ih]] n m nA mA s s' hn hm.
  destruct (projection_constructor_normal_form ha eu hn) as [na [nAa [hna en]]].
  destruct (projection_constructor_normal_form ha' eu' hm) as [nb [nAb [hnb em]]].
  eapply normal_form_eqb_trans; [exact en|].
  eapply normal_form_eqb_trans.
  - exact (comparison_complete_at_types wfΣ hNorm hInj hretype hc ih hna hnb).
  - exact (normal_form_eqb_sym Σ _ _ em).
Qed.
Lemma normal_whnf_construct_args {Γ i k u args n v params nA s md id cd} :
  declared_constructor Σ (i,k) md id cd -> eta_record id = false ->
  deep_normal_whnf Σ Γ (tConstruct i k u args) n (tInd i v params) nA s ->
  ∑ nargs, (n = nfConstruct i k (normal_instance u) nargs) ×
    deep_args Σ Γ args (List.rev (cstr_telescope i md cd u)) nargs.
Proof.
  intros hd he hn. unfold deep_normal_whnf in hn. depelim hn.
  - pose proof (hd1 := hd). pose proof (hd2 := d).
    unshelve eapply declared_constructor_to_gen in hd1, hd2; tea.
    destruct (declared_constructor_inj hd1 hd2) as [emd [eid ecd]].
    subst mdecl idecl cdecl. exists nargs. split; [reflexivity|assumption].
  - exfalso. exact (declared_inductive_eta_clash wfΣ (proj1 hd) (proj1 d) he e).
  - exfalso. eapply mkApps_cofix_not_construct; eassumption.
  - exfalso. eapply deep_neutral_construct_absurd; eassumption.
Qed.
Lemma record_constructor_projection_pairs (hretype : @DeepNormalRetype cf Σ)
    {Γ ind md id cd u v pars args args'} :
  declared_constructor Σ (ind,0) md id cd -> eta_record id = true ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  cmp_universe_instance (compare_universe Σ Conv) u v ->
  #|pars| = md.(ind_npars) ->
  ctx_inst (typing Σ) Γ pars (List.rev md.(ind_params)@[u]) ->
  ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope ind md cd u)) ->
  typing Σ Γ (tConstruct ind 0 u args) (tInd ind u pars) ->
  cumulSpec0 typing Σ Γ Conv (tConstruct ind 0 u args) (tConstruct ind 0 v args')
    (tInd ind u pars) ->
  All2 (@complete_arg_pair cf Σ Γ) args args' ->
  All2 (@complete_arg_pair cf Σ Γ)
    (pars ++ record_projections ind md id u pars (tConstruct ind 0 u args))
    (pars ++ record_projections ind md id u pars (tConstruct ind 0 v args')).
Proof.
  intros hd heta cu hcmp hlen hip hctx hx hcctor hall.
  apply All2_app.
  - exact (complete_arg_pairs_of_ctx_inst
      (cumul_ctx_inst_refl_complete wfΣ hNorm hInj hip)).
  - rw /record_projections. apply all2_mapi_nth.
    intros k pd hk.
    pose proof (hla := ctx_inst_length hctx).
    rw context_assumptions_rev /cstr_telescope context_assumptions_app
      !context_assumptions_subst_instance
      -(declared_minductive_ind_npars (proj1 (proj1 hd))) in hla.
    pose proof (hfields := PCUICAnnotatedProjection.record_eta_fields hd heta).
    pose proof (hbound := nth_error_Some_length hk).
    destruct (nth_error args (md.(ind_npars) + k)) as [a|] eqn:ha.
    2:{ apply nth_error_None in ha. lia. }
    destruct (All2_nth_error_Some (md.(ind_npars) + k) a hall ha)
      as [a' [ha' hab]].
    exists (subst0 (tConstruct ind 0 u args :: List.rev pars) pd.(proj_type)@[u]).
    split.
    + exact (record_projection_conv wfΣ hd hk hlen hip cu hx hcctor).
    + eapply (comparison_complete_projection_constructors hretype
        (p := mkProjection ind md.(ind_npars) k));
        [exact ha|exact ha'|exact (normal_form_eqb_refl Σ _)
        |exact ((proj2 (normal_instance_eqb_spec Σ u v)) hcmp)|exact hab].
Qed.

Lemma eta_record_constructor_index {ind k md id cd} :
  declared_constructor Σ (ind,k) md id cd -> eta_record id = true -> k = 0.
Proof.
  intros [_ hk] he. unfold eta_record in he.
  destruct (ind_ctors id) as [|cd0 [|cd1 cds]] eqn:ec; try discriminate he.
  destruct k; [reflexivity|]. cbn in hk. rw nth_error_nil in hk. discriminate hk.
Qed.

Lemma rule_Construct (hretype : @DeepNormalRetype cf Σ)
    Γ i k u v args args' md id cd :
  wf_local Σ Γ -> declared_constructor Σ (i,k) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  consistent_instance_ext Σ md.(ind_universes) v ->
  cmp_universe_instance (compare_universe Σ Conv) u v ->
  cumul_ctx_inst (fun Δ a b T => cumulSpec0 typing Σ Δ Conv a b T ×
    @ComparisonCompleteAt cf Σ Δ a b T) Γ args args'
    (List.rev (cstr_telescope i md cd u)) ->
  @ComparisonCompleteAt cf Σ Γ (tConstruct i k u args) (tConstruct i k v args')
    (cstr_node_type i md cd u args).
Proof.
  intros hwΓ hd cu cv hcmp hargs n m nA mA s s' hn hm.
  pose proof (hs := deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ hn)).
  pose proof (hs' := deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ hm)).
  destruct (Sort.is_prop s) eqn:hp.
  { assert (hp' : Sort.is_prop s' = true).
    { rw -(sort_is_prop_unique wfΣ hNorm hInj hs hs'). exact hp. }
    exact (complete_proof_case wfΣ hNorm hInj hp hp' hn hm). }
  pose proof (hp' := sort_is_prop_unique wfΣ hNorm hInj hs' hs). rw hp in hp'.
  destruct (deep_normal_reduction_certificate hn hp)
    as [A1 [X [[hrA hrt] hw]]].
  destruct (deep_normal_reduction_certificate hm hp')
    as [A2 [Y [[hrA' hrt'] hw']]].
  pose proof (ea := whred_from_whnf wfΣ hNorm hInj
    (fst (deep_red_type_parts hrA)) (dn_whnf_ind Σ Γ i u
      (firstn (context_assumptions md.(ind_params)) args ++ cstr_node_indices i md cd u args))).
  subst A1.
  pose proof (ea' := whred_from_whnf wfΣ hNorm hInj
    (fst (deep_red_type_parts hrA')) (dn_whnf_ind Σ Γ i u
      (firstn (context_assumptions md.(ind_params)) args ++ cstr_node_indices i md cd u args))).
  subst A2.
  pose proof (ex := whred_from_whnf wfΣ hNorm hInj
    (fst (deep_red_term_parts hrt)) (dn_whnf_construct Σ Γ i k u args)).
  pose proof (ey := whred_from_whnf wfΣ hNorm hInj
    (fst (deep_red_term_parts hrt')) (dn_whnf_construct Σ Γ i k v args')).
  subst X Y.
  pose proof (hall := complete_arg_pairs_of_ctx_inst hargs).
  destruct (eta_record id) eqn:heta.
  - pose proof (ek := eta_record_constructor_index hd heta). subst k.
    destruct (normal_whnf_record_form wfΣ (proj1 hd) heta hw)
      as [cd1 [nargs [[hcd1 en] ha]]].
    destruct (normal_whnf_record_form wfΣ (proj1 hd) heta hw')
      as [cd2 [margs [[hcd2 em] hb]]].
    pose proof (hcd := proj2 hd). rw hcd in hcd1, hcd2.
    injection hcd1 as e1. injection hcd2 as e2. subst cd1 cd2 n m.
    set (pars := firstn (context_assumptions md.(ind_params)) args ++ cstr_node_indices i md cd u args) in *.
    destruct (inversion_tInd hs) as [md' [id' [_ [hd' [_ hip]]]]].
    pose proof (hd1 := proj1 hd). pose proof (hd2 := hd').
    unshelve eapply declared_inductive_to_gen in hd1, hd2; tea.
    destruct (declared_inductive_inj hd1 hd2) as [emd eid]. subst md' id'.
    rw /ind_telescope (eta_record_no_indices heta) in hip.
    pose proof (hl0 := ctx_inst_length hip).
    rw context_assumptions_rev context_assumptions_subst_instance in hl0.
    assert (hlen : #|pars| = md.(ind_npars)).
    { transitivity (context_assumptions md.(ind_params)); [exact hl0|].
      symmetry. exact (declared_minductive_ind_npars (proj1 (proj1 hd))). }
    change (ctx_inst (typing Σ) Γ pars (List.rev md.(ind_params)@[u])) in hip.
    pose proof (hsem := cumul_ctx_inst_impl hargs
      (cumul' := fun Δ a b T => cumulSpec0 typing Σ Δ Conv a b T)
      (fun a b T h => fst h)).
    assert (hcctor : cumulSpec0 typing Σ Γ Conv (tConstruct i 0 u args)
      (tConstruct i 0 v args') (tInd i u pars)).
    { eapply cumul_Construct; eassumption. }
    pose proof (htyped := cumul_ctx_inst_impl hargs
      (cumul' := typed_cumul (Σ := Σ))
      (fun a b T h => (fst h, cumul_typing wfΣ Γ Conv a b T (fst h)))).
    pose proof (hctx := cumul_ctx_inst_left htyped).
    pose proof (hpairs := record_constructor_projection_pairs hretype hd heta cu hcmp
      hlen hip hctx (normal_derivation_typing Σ _ hn) hcctor hall).
    cbn [normal_form_eqb]. rw !eqb_refl !normal_form_eqb_refl /=.
    eapply (args_complete wfΣ hNorm hInj hretype Γ
      (List.rev (cstr_telescope i md cd u)) [] [] []).
    + exact hwΓ.
    + constructor.
    + exact (wf_tele_cstr wfΣ hwΓ hd cu).
    + exact hpairs.
    + rw subst_telescope_empty. exact ha.
    + rw subst_telescope_empty. exact hb.
  - destruct (normal_whnf_construct_args hd heta hw) as [nargs [en ha]].
    destruct (normal_whnf_construct_args hd heta hw') as [margs [em hb]].
    subst n m. cbn [normal_form_eqb]. rw !eqb_refl.
    rw ((proj2 (normal_instance_eqb_spec Σ u v)) hcmp) /=.
    eapply (args_instances_complete wfΣ hNorm hInj hretype
      (conv_boundary_ind_lookup (wfΣ := wfΣ) (proj1 hd)) cu cv hcmp hwΓ
      (List.rev (md.(ind_params) ,,, cd.(cstr_args))) [] [] []).
    + apply wf_tele_of_wf_local. rw List.rev_involutive app_context_nil_l.
      exact (conv_boundary_cstr_telescope_decl (wfΣ := wfΣ) hd).
    + constructor.
    + exact hall.
    + rw subst_telescope_empty. rw /cstr_telescope
        -subst_instance_app_ctx -subst_instance_rev in ha. exact ha.
    + rw subst_telescope_empty. rw /cstr_telescope
        -subst_instance_app_ctx -subst_instance_rev in hb. exact hb.
Qed.
End ConstructorCompleteness.

Section NeutralObservationCompleteness.

Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ) (hne : Property2 Σ).

(** [Property2] already observes arbitrary normalized arguments. The fresh
    variable has type [A -> Prop]; on the right it is retyped to [B -> Prop].
    The applications stay neutral even when their arguments are reducible,
    functions, eta-records, or proofs. Only the supplied argument derivations
    are weakened; no new normalization existence premise is needed. *)
Lemma comparison_complete_observe {Γ t u A B r n m nA nB s s'} :
  cumulSpec0 typing Σ Γ Conv A B (tSort r) ->
  cumulSpec0 typing Σ Γ Conv t u A ->
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Γ u m B nB s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros hAB hc hn hm.
  pose proof (hAn := deep_normal_boundary Σ _ _ _ _ _ _ hn).
  pose proof (hBn := deep_normal_boundary Σ _ _ _ _ _ _ hm).
  pose proof (hA := deep_type_has_type Σ _ _ _ _ hAn).
  pose proof (hB := deep_type_has_type Σ _ _ _ _ hBn).
  pose proof (hwΓ := typing_wf_local hA).
  pose proof (es := chain_sort_indices wfΣ hNorm hInj
    (chain_cons (r; hAB) (chain_nil Σ Γ B)) hA hB).
  pose proof (hABs := conversion_retype wfΣ hAB hA).
  set (na := {| binder_name := nAnon; binder_relevance := relevance_of_sort s |}).
  set (U := Sort.super sProp).
  set (P := tProd na s U A (tSort sProp)).
  set (P' := tProd na s' U B (tSort sProp)).
  set (S := Sort.sort_of_product s U).
  set (fn := {| binder_name := nAnon; binder_relevance := relevance_of_sort S |}).
  set (dd := vass fn S P).
  assert (hj : lift_typing typing Σ Γ (j_vass_s na A s)).
  { split; [exact tt|]. exists s. split; [exact hA|]. split; reflexivity. }
  assert (hwA : wf_local Σ (Γ ,, vass na s A)).
  { apply localenv_cons_abs; assumption. }
  pose proof (hProp := type_Sort Σ (Γ ,, vass na s A) sProp hwA I).
  pose proof (hP := type_Prod Σ Γ na A (tSort sProp) s U hj hProp).
  assert (hPP' : cumulSpec0 typing Σ Γ Conv P P' (tSort S)).
  { eapply cumul_Prod;
      [reflexivity|exact es|exact (typing_wf_sort wfΣ hB)
      |apply compare_sort_refl|exact (wf_sort_super (Σ := Σ) (u := sProp) I)|exact hj|exact hABs|].
    apply cumul_Refl. exact hProp. }
  assert (hw : wf_local Σ (Γ ,, dd)).
  { apply localenv_cons_abs; [exact hwΓ|].
    split; [exact tt|]. exists S. split; [exact hP|]. split; reflexivity. }
  pose proof (hr := nren_weaken (Ξ := [dd]) hw).
  pose proof (htn := certified_derivation_rename hn _ _ hr).
  pose proof (hum := certified_derivation_rename hm _ _ hr).
  pose proof (hAl := certified_derivation_rename hAn _ _ hr).
  pose proof (hBl := certified_derivation_rename hBn _ _ hr).
  pose proof (hcl := nren_cumul hr (deep_normal_soundness Σ _ _ _ _ _ _ hn) hc).
  pose proof (hABl := nren_cumul hr hA hABs).
  rw -!lift_rename in htn, hum, hAl, hBl, hcl, hABl.
  cbn in htn, hum, hAl, hBl, hcl, hABl.
  rw -!lift_rename in htn, hum, hAl, hBl.
  pose proof (hf := type_Rel Σ (Γ ,, dd) 0 dd hw eq_refl).
  pose proof (hPl := weakening Σ Γ [dd] _ _ wfΣ hw hP).
  pose proof (hPP'l := nren_cumul hr hP hPP').
  rw -!lift_rename in hPP'l.
  cbn [lift P P'] in hPP'l, hPl, hf.
  pose proof (hf' := type_Cumul Σ (Γ ,, dd) (tRel 0) _ _ S hf
    (cumul_typing wfΣ _ Conv _ _ _ hPP'l).2 hPP'l).
  assert (hne0 : deep_neutral Σ (Γ ,, dd) (tRel 0) (nfRel 0) (lift0 1 P) S).
  { eapply dn_neutral_rel with (decl := dd); [reflexivity|apply dn_whne_rel; reflexivity
      |exact hPl|apply normal_sort_eqb_refl]. }
  destruct (inversion_tProd hPl) as [hjl hPropl].
  assert (hPropn : deep_type Σ ((Γ ,, dd) ,, vass na s (lift0 1 A))
    (tSort sProp) (nfSort sProp) U).
  { eapply dn_type_red.
    - eapply dn_red_type; [exact hPropl|apply dn_red_refl|apply dn_whnf_sort|].
      apply cumul_Refl. exact hPropl.
    - eapply dn_type_sort; [exact hPropl|apply normal_sort_eqb_refl]. }
  destruct (inversion_tProd (cumul_typing wfΣ _ Conv _ _ _ hPP'l).2)
    as [hj'l hProp'l].
  assert (hPropn' : deep_type Σ ((Γ ,, dd) ,, vass na s' (lift0 1 B))
    (tSort sProp) (nfSort sProp) U).
  { eapply dn_type_red.
    - eapply dn_red_type; [exact hProp'l|apply dn_red_refl|apply dn_whnf_sort|].
      apply cumul_Refl. exact hProp'l.
    - eapply dn_type_sort; [exact hProp'l|apply normal_sort_eqb_refl]. }
  assert (hneL : whne Σ (Γ ,, dd)
    (tApp na s U (lift0 1 A) (tSort sProp) (tRel 0) (lift0 1 t))).
  { apply dn_whne_app; [apply dn_whne_rel; reflexivity|reflexivity]. }
  assert (hneR : whne Σ (Γ ,, dd)
    (tApp na s' U (lift0 1 B) (tSort sProp) (tRel 0) (lift0 1 u))).
  { apply dn_whne_app; [apply dn_whne_rel; reflexivity|reflexivity]. }
  assert (hL : deep_neutral Σ (Γ ,, dd)
    (tApp na s U (lift0 1 A) (tSort sProp) (tRel 0) (lift0 1 t))
    (nfApp na.(binder_relevance) s U (nfRel 0) (rename_nf (lift_renaming 1 0) nA)
      (nfSort sProp) (rename_nf (lift_renaming 1 0) n)) (tSort sProp) U).
  { eapply dn_neutral_app; [exact hneL|reflexivity|exact hjl|exact hf|exact hne0
      |exact hAl|exact hPropn|exact htn|exact I|apply normal_sort_eqb_refl]. }
  assert (hR : deep_neutral Σ (Γ ,, dd)
    (tApp na s' U (lift0 1 B) (tSort sProp) (tRel 0) (lift0 1 u))
    (nfApp na.(binder_relevance) s' U (nfRel 0) (rename_nf (lift_renaming 1 0) nB)
      (nfSort sProp) (rename_nf (lift_renaming 1 0) m)) (tSort sProp) U).
  { eapply dn_neutral_app; [exact hneR|reflexivity|exact hj'l|exact hf'|exact hne0
      |exact hBl|exact hPropn'|exact hum|exact I|].
    apply normal_sort_eqb_spec. apply compare_sort_product'; [exact es|apply compare_sort_refl]. }
  assert (hobs : cumulSpec0 typing Σ (Γ ,, dd) Conv
    (tApp na s U (lift0 1 A) (tSort sProp) (tRel 0) (lift0 1 t))
    (tApp na s' U (lift0 1 B) (tSort sProp) (tRel 0) (lift0 1 u)) (tSort sProp)).
  { eapply cumul_App;
      [reflexivity|exact es|exact (typing_wf_sort wfΣ hB)
      |apply compare_sort_refl|exact (wf_sort_super (Σ := Σ) (u := sProp) I)|exact hjl|exact hABl| | |exact hcl].
    - apply cumul_Refl. exact hPropl.
    - apply cumul_Refl. exact hf. }
  pose proof (ee := hne _ _ _ _ _ _ _ _ _ _ hneL hneR hobs hL hR).
  cbn [normal_form_eqb] in ee.
  move/andP: ee => [_ ee].
  rw rename_nf_eqb in ee; [apply lift_renaming_injective|exact ee].
Qed.
(** This proof does not use any of the completeness induction's callbacks
    or transport properties. Its only comparison oracle is [Property2]. *)
Theorem comparison_complete_by_observation : @DeepNormalComparisonComplete cf Σ.
Proof.
  intros Γ t u A n m nA mA s s' hn hm hc.
  eapply comparison_complete_observe; [|exact hc|exact hn|exact hm].
  apply cumul_Refl. exact (deep_type_has_type Σ _ _ _ _
    (deep_normal_boundary Σ _ _ _ _ _ _ hn)).
Qed.

Lemma deep_normal_retype : @DeepNormalRetype cf Σ.
Proof.
  intros Γ t A B r n m nA nB s s' hAB hn hm.
  eapply comparison_complete_observe; [exact hAB| |exact hn|exact hm].
  apply cumul_Refl. exact (deep_normal_soundness Σ _ _ _ _ _ _ hn).
Qed.

Lemma type_comparison_complete_of_conversion {Γ A B r} :
  cumulSpec0 typing Σ Γ Conv A B (tSort r) ->
  @TypeComparisonCompleteAt cf Σ Γ A B.
Proof.
  intro hc. destruct (cumul_typing wfΣ Γ Conv A B _ hc) as [hA hB].
  eapply type_comparison_complete_at; [exact wfΣ|exact hNorm|exact hInj
    |exact hA|exact hB|].
  intros n m nA mA s s' hn hm.
  exact (comparison_complete_by_observation _ _ _ _ _ _ _ _ _ _ hn hm hc).
Qed.

Lemma deep_type_vass_move : @DeepTypeVassMove cf Σ.
Proof.
  intros Γ na na' s s' A A' B n m sB sB' ena es esB hc h g.
  pose proof (hB := deep_type_has_type Σ _ _ _ _ h).
  pose proof (hB' := deep_type_has_type Σ _ _ _ _ g).
  pose proof (hwf := typing_wf_local hB).
  pose proof (hwf' := typing_wf_local hB').
  depelim hwf. depelim hwf'.
  pose proof (hA := unlift_TypUniv l).
  pose proof (hA' := unlift_TypUniv l0).
  pose proof (hP := type_Prod Σ Γ na A B s sB l hB).
  pose proof (hP' := type_Prod Σ Γ na' A' B s' sB' l0 hB').
  assert (hPP' : cumulSpec0 typing Σ Γ Conv
    (tProd na s sB A B) (tProd na' s' sB' A' B) (tSort (Sort.sort_of_product s sB))).
  { eapply cumul_Prod; [exact ena|exact es|exact (typing_wf_sort wfΣ hA')
      |exact esB|exact (typing_wf_sort wfΣ hB')|exact l|exact hc|].
    apply cumul_Refl. exact hB. }
  pose proof (hS := type_Sort Σ Γ s (typing_wf_local hA) (typing_wf_sort wfΣ hA)).
  pose proof (hS' := type_Sort Σ Γ s' (typing_wf_local hA') (typing_wf_sort wfΣ hA')).
  destruct (@deep_type_normalization_in cf Σ hNorm Γ A (tSort s)
    (Sort.super s) hA hS) as [nAS [nA hnA]].
  destruct (@deep_type_normalization_in cf Σ hNorm Γ A' (tSort s')
    (Sort.super s') hA' hS') as [mAS [mA hmA]].
  assert (dP : deep_type Σ Γ (tProd na s sB A B)
                 (nfProd na.(binder_relevance) s sB nA n)
                 (Sort.sort_of_product s sB)).
  { eapply dn_type_red.
    - eapply dn_red_type; [exact hP|apply dn_red_refl|apply dn_whnf_prod|].
      apply cumul_Refl. exact hP.
    - eapply dn_type_prod; [exact hP|apply normal_sort_eqb_refl
        |exact (deep_normal_sort_type wfΣ hnA)|exact h]. }
  assert (dP' : deep_type Σ Γ (tProd na' s' sB' A' B)
                 (nfProd na'.(binder_relevance) s' sB' mA m)
                 (Sort.sort_of_product s' sB')).
  { eapply dn_type_red.
    - eapply dn_red_type; [exact hP'|apply dn_red_refl|apply dn_whnf_prod|].
      apply cumul_Refl. exact hP'.
    - eapply dn_type_prod; [exact hP'|apply normal_sort_eqb_refl
        |exact (deep_normal_sort_type wfΣ hmA)|exact g]. }
  pose proof (e := type_comparison_complete_of_conversion hPP' _ _ _ _ dP dP').
  cbn [normal_form_eqb] in e. move/andP: e => [_ e]. exact e.
Qed.

Lemma deep_case_irrel : @DeepCaseIrrel cf Σ.
Proof.
  intros Γ ci p p' c c' brs brs' md id A n m nA mA s s' hd hirr hc hn hm.
  exact (comparison_complete_by_observation _ _ _ _ _ _ _ _ _ _ hn hm hc).
Qed.
(** Semantic substitution supplies the comparison after substitution, then
    the observer theorem compares the given forms. A definition is handled
    through let congruence and the two zeta equations, permitting the right
    substituend to be convertible to, rather than literally, its body. *)
Lemma deep_normal_subst : @DeepNormalSubst cf Σ.
Proof.
  intros Γ dd A u u' x x' C hs hcu ihu hxx ihx.
  destruct (cumul_typing wfΣ Γ Conv u u' A hcu) as [huA hu'A].
  destruct (cumul_typing wfΣ (Γ ,, dd) Conv x x' C hxx) as [hx hx'].
  pose proof (hwΓ := typing_wf_local huA).
  pose proof (hwExt := typing_wf_local hx).
  destruct (PCUICSubslet.subslet_nth_error (decl := dd) (n := 0) hs eq_refl)
    as [v [ev [hu eh]]].
  cbn in ev. noconf ev. cbn in hu. rw subst_empty in hu.
  pose proof (hcuD := conversion_along_cumul_path Γ Conv u u' A dd.(decl_type)
    (typing_unique_path wfΣ Γ u A dd.(decl_type) huA hu) hcu).
  destruct (cumul_typing wfΣ Γ Conv u u' _ hcuD) as [_ hu'].
  assert (hsub : cumulSpec0 typing Σ Γ Conv (x{0 := u}) (x'{0 := u'}) (C{0 := u})).
  { destruct dd as [na [b|] D sd].
    - cbn in eh. rw subst_empty in eh. subst b.
      destruct (All_local_env_tip hwExt) as [_ hj].
      destruct (PCUICAnnotatedTypingBoundary.annotated_typing_boundary hx) as [sc hC].
      assert (hlet : cumulSpec0 typing Σ Γ Conv
        (tLetIn na sd u D x C) (tLetIn na sd u' D x' C) (C{0 := u})).
      { eapply cumul_LetIn; [reflexivity|apply compare_sort_refl
          |exact (typing_wf_sort wfΣ (unlift_TypUniv hj))|exact hj|exact hcuD| | |exact hxx].
        - apply cumul_Refl. exact (unlift_TypUniv hj).
        - apply cumul_Refl. exact hC. }
      assert (zl : cumulSpec0 typing Σ Γ Conv (tLetIn na sd u D x C) (x{0 := u}) (C{0 := u})).
      { eapply cumul_zeta; eassumption. }
      pose proof (hlet' := (cumul_typing wfΣ Γ Conv _ _ _ hlet).2).
      destruct (inversion_tLetIn hlet') as [sc' [hj' [hC' hbody']]].
      assert (zr : cumulSpec0 typing Σ Γ Conv
        (tLetIn na sd u' D x' C) (x'{0 := u'}) (C{0 := u'})).
      { eapply cumul_zeta; eassumption. }
      eapply cumul_Trans; [exact (wf_local_closed_context hwΓ)| |].
      + apply cumul_Sym. exact zl.
      + eapply cumul_Trans; [exact (wf_local_closed_context hwΓ)|exact hlet|].
        exact (conversion_retype wfΣ zr hlet').
    - assert (hss : conv_subslet (Σ := Σ) Γ [u] [u'] [vass na sd D]).
      { eapply conv_subslet_ass; [constructor| | |]; rw subst_empty; assumption. }
      pose proof (hleft := substitution_cumulSpec0_0 hs hwExt hxx).
      pose proof (hright := typing_subst_congr_list hwΓ hss hx').
      eapply cumul_Trans; [exact (wf_local_closed_context hwΓ)|exact hleft|exact hright]. }
  intros n m nC mC s s' hn hm.
  exact (comparison_complete_by_observation _ _ _ _ _ _ _ _ _ _ hn hm hsub).
Qed.
Lemma deep_normal_of_nonprop_whnf {Γ t n A nA s} :
  Sort.is_prop s = false -> whnf Σ Γ t ->
  deep_normal_whnf Σ Γ t n A nA s -> deep_normal Σ Γ t n A nA s.
Proof.
  intros hp hw hn.
  pose proof (hty := normal_derivation_typing Σ _ hn).
  pose proof (hA := deep_normal_whnf_boundary Σ _ _ _ _ _ _ hn).
  pose proof (hAs := normal_derivation_type_sorting Σ _ hA).
  pose proof (hwA := normal_derivation_type_whnf hA).
  eapply dn_normal_red; [| |exact hn|exact hp].
  - eapply dn_red_type; [exact hAs|apply dn_red_refl|exact hwA|].
    apply cumul_Refl. exact hAs.
  - eapply dn_red_term; [exact hAs|exact hty|apply dn_red_refl|exact hw|].
    apply cumul_Refl. exact hty.
Qed.

Lemma deep_case_iota : @DeepCaseIota cf Σ.
Proof.
  intros Γ ci p p' c c' brs brs' typs indices k u u' args args' br br'
    A X Y n m nA mA s s' hcc ihc hbrs rc rc' hb hb' rx ry
    hnode hrt hrt' hp hp' hn hm.
  destruct (normal_derivation_atom_sound wfΣ _ hrt) as [ht cx].
  destruct (normal_derivation_atom_sound wfΣ _ hrt') as [ht' cy].
  assert (hc : cumulSpec0 typing Σ Γ Conv X Y A).
  { eapply cumul_Trans; [exact (typing_closed_context ht)| |].
    - apply cumul_Sym. exact cx.
    - eapply cumul_Trans; [exact (typing_closed_context ht)|exact hnode|exact cy]. }
  pose proof (hX := (deep_red_term_parts hrt).2).
  pose proof (hY := (deep_red_term_parts hrt').2).
  exact (comparison_complete_by_observation _ _ _ _ _ _ _ _ _ _
    (deep_normal_of_nonprop_whnf hp hX hn) (deep_normal_of_nonprop_whnf hp' hY hm) hc).
Qed.

Theorem deep_normal_comparison_complete : @DeepNormalComparisonComplete cf Σ.
Proof. exact comparison_complete_by_observation. Qed.
End NeutralObservationCompleteness.

Section ConstructorWiring.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ) (hne : Property2 Σ).

Definition comparison_complete_three Xconst Xfix Xcofix :=
  let hretype := deep_normal_retype wfΣ hNorm hInj hne in
  comparison_complete_four wfΣ hNorm hInj hne
    (deep_type_vass_move wfΣ hNorm hInj hne) hretype
    (deep_normal_subst wfΣ hNorm hInj hne)
    (deep_normal_app_annot wfΣ hNorm hInj hne hretype)
    (deep_case_iota wfΣ hNorm hInj hne) (deep_case_irrel wfΣ hNorm hInj hne)
    (rule_Construct wfΣ hNorm hInj hretype) Xconst Xfix Xcofix.
End ConstructorWiring.

(** The unrestricted substitution premise was false, even for well-typed
    bodies.  In [P : Prop, Q : Prop, R := Q : Prop], [R] and [Q] compare.
    Substituting [P] for [R] makes their forms [nfRel 1] and [nfRel 0].
    The typed-substitution premise of [DeepNormalSubst] rejects precisely
    this replacement of a definition by a term other than its body. *)
Section SubstitutionCounterexample.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ).
Definition subst_counterexample_na : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition subst_counterexample_U := Sort.super sProp.
Definition subst_counterexample_d := vass subst_counterexample_na subst_counterexample_U (tSort sProp).
Definition subst_counterexample_Γ := [subst_counterexample_d; subst_counterexample_d].
Definition subst_counterexample_dd := vdef subst_counterexample_na subst_counterexample_U (tRel 0) (tSort sProp).

Lemma subst_counterexample_wf_ass Γ : wf_local Σ Γ -> wf_local Σ (Γ ,, subst_counterexample_d).
Proof.
  intro hw. apply localenv_cons_abs; [exact hw|].
  split; [exact tt|]. exists subst_counterexample_U. split.
  - apply type_Sort; [exact hw|exact I].
  - split; reflexivity.
Qed.

Lemma subst_counterexample_wf : wf_local Σ subst_counterexample_Γ.
Proof. apply subst_counterexample_wf_ass. apply subst_counterexample_wf_ass. constructor. Qed.

Lemma subst_counterexample_wf_def : wf_local Σ (subst_counterexample_Γ ,, subst_counterexample_dd).
Proof.
  apply localenv_cons_def; [exact subst_counterexample_wf|].
  split.
  - exact (type_Rel Σ subst_counterexample_Γ 0 subst_counterexample_d subst_counterexample_wf eq_refl).
  - exists subst_counterexample_U. split.
    + exact (type_Sort Σ subst_counterexample_Γ sProp subst_counterexample_wf I).
    + split; reflexivity.
Qed.

Lemma subst_counterexample_body_conversion :
  cumulSpec0 typing Σ (subst_counterexample_Γ ,, subst_counterexample_dd) Conv
    (tRel 0) (tRel 1) (tSort sProp).
Proof.
  exact (cumul_rel typing Σ (subst_counterexample_Γ ,, subst_counterexample_dd) Conv
    0 (tRel 0) subst_counterexample_dd subst_counterexample_wf_def eq_refl eq_refl).
Qed.

Lemma subst_counterexample_incoherent :
  PCUICSubslet.subslet Σ subst_counterexample_Γ [tRel 1] [subst_counterexample_dd] -> False.
Proof. intro h. depelim h. discriminate H. Qed.

Lemma subst_counterexample_rel_normal Γ i :
  wf_local Σ Γ -> nth_error Γ i = Some subst_counterexample_d ->
  deep_normal Σ Γ (tRel i) (nfRel i) (tSort sProp) (nfSort sProp) subst_counterexample_U.
Proof.
  intros hw hi.
  pose proof (hs := type_Sort Σ Γ sProp hw I).
  pose proof (ht := type_Rel Σ Γ i subst_counterexample_d hw hi).
  cbn [subst_counterexample_d lift] in ht.
  assert (hne : whne Σ Γ (tRel i)).
  { apply dn_whne_rel. rw hi. reflexivity. }
  assert (hA : deep_type Σ Γ (tSort sProp) (nfSort sProp) subst_counterexample_U).
  { eapply dn_type_red.
    - apply dn_red_type; [exact hs|apply dn_red_refl|apply dn_whnf_sort|].
      apply cumul_Refl. exact hs.
    - apply dn_type_sort; [exact hs|apply normal_sort_eqb_refl]. }
  eapply dn_normal_red.
  - apply dn_red_type; [exact hs|apply dn_red_refl|apply dn_whnf_sort|].
    apply cumul_Refl. exact hs.
  - apply dn_red_term; [exact hs|exact ht|apply dn_red_refl|apply dn_whnf_ne; exact hne|].
    apply cumul_Refl. exact ht.
  - eapply dn_normal_neutral.
    + exact ht.
    + apply dn_type_sort; [exact hs|apply normal_sort_eqb_refl].
    + exact I.
    + intros; discriminate.
    + eapply dn_neutral_rel; [exact hi|exact hne|exact hs|apply normal_sort_eqb_refl].
    + exact hA.
    + apply normal_form_eqb_refl.
    + apply normal_sort_eqb_refl.
  - reflexivity.
Qed.

(** This is the old statement, preserved only to check its counterexample. *)
Definition unrestricted_normal_substitution : Type :=
  forall Γ (dd : context_decl) A u u' x x' C,
    cumulSpec0 typing Σ Γ Conv u u' A ->
    @ComparisonCompleteAt cf Σ Γ u u' A ->
    @ComparisonCompleteAt cf Σ (Γ ,, dd) x x' C ->
    @ComparisonCompleteAt cf Σ Γ (x {0 := u}) (x' {0 := u'}) (C {0 := u}).

Lemma deep_normal_subst_unrestricted_counterexample :
  unrestricted_normal_substitution -> False.
Proof.
  intro hsubst.
  assert (hbody : @ComparisonCompleteAt cf Σ (subst_counterexample_Γ ,, subst_counterexample_dd)
    (tRel 0) (tRel 1) (tSort sProp)).
  { intros n m nA mA s s' hn hm.
    eapply (deep_normal_whred_form wfΣ hNorm hInj); [|exact hn|exact hm].
    eapply dn_red_step; [|apply dn_red_refl].
    exact (dn_rel Σ (subst_counterexample_Γ ,, subst_counterexample_dd) 0 (tRel 0) eq_refl). }
  pose proof (hu := type_Rel Σ subst_counterexample_Γ 1 subst_counterexample_d subst_counterexample_wf eq_refl).
  cbn [subst_counterexample_d lift] in hu.
  pose proof (hcomp := hsubst subst_counterexample_Γ subst_counterexample_dd (tSort sProp)
    (tRel 1) (tRel 1) (tRel 0) (tRel 1) (tSort sProp)
    (cumul_Refl typing Σ _ Conv _ _ hu)
    (comparison_complete_refl wfΣ hNorm hInj _ _ _) hbody).
  pose proof (hn := subst_counterexample_rel_normal subst_counterexample_Γ 1 subst_counterexample_wf eq_refl).
  pose proof (hm := subst_counterexample_rel_normal subst_counterexample_Γ 0 subst_counterexample_wf eq_refl).
  pose proof (e := hcomp _ _ _ _ _ _ hn hm).
  discriminate e.
Qed.
End SubstitutionCounterexample.
