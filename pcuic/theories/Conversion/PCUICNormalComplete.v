(* Distributed under the terms of the MIT license. *)
(** Completeness of the deep comparison: the converse of
    [deep_normal_comparison_sound]. *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICGlobalEnv PCUICConversionChain
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICWfUniverses
  PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalForms PCUICNormalFormEquality PCUICNormalInjectivity.
From Stdlib Require Import ssreflect ssrbool.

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
  normal_derivation Σ (nj_step Γ t u) -> value_former t = false.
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

Lemma normal_derivation_step_head_not_cofix j (h : normal_derivation Σ j) :
  step_head_property j.
Proof.
  induction h; cbn [step_head_property] in *; try exact tt.
  all: unfold head_cofix in *.
  all: rw ?head_tapp ?head_mkApps; try reflexivity.
  (* the application congruence is the one case that recurses *)
  rw (head_tapp (mk_app_annot na sA sB A B a) f). exact IHh.
Qed.

Lemma step_not_mkApps_cofix Γ mfix idx args u :
  normal_derivation Σ (nj_step Γ (mkApps (tCoFix mfix idx) args) u) -> False.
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

Lemma normal_derivation_whne_value j (h : normal_derivation Σ j) :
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
  normal_derivation Σ (nj_whne Γ t) -> value_former t = false.
Proof. intro h. exact (fst (normal_derivation_whne_value _ h)). Qed.

Lemma whne_not_mkApps_cofix Γ mfix idx args :
  normal_derivation Σ (nj_whne Γ (mkApps (tCoFix mfix idx) args)) -> False.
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

Lemma normal_derivation_step_fix j (h : normal_derivation Σ j) :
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
        normal_derivation Σ (nj_step Γ a.(aa_arg) a') ->
        (forall w, normal_derivation Σ (nj_step Γ a.(aa_arg) w) -> w = a') ->
        v = mkApps (tFix mfix idx)
              (pre ++ mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod)
                 a.(aa_dom) a.(aa_cod) a' :: suffix)
  | _ => unit
  end.

Lemma normal_derivation_step_fix_arg j (h : normal_derivation Σ j) :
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
            + (∑ a', normal_derivation Σ (nj_step Γ a.(aa_arg) a'))))
  | _ => unit
  end.

Lemma normal_derivation_step_fix_cases j (h : normal_derivation Σ j) :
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
  | H : normal_derivation _ (nj_step _ (mkApps (tCoFix _ _) _) _) |- _ =>
      exact (step_not_mkApps_cofix _ _ _ _ _ H)
  | H : normal_derivation _ (nj_step _ _ _) |- _ =>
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
  | nj_step Γ t u => forall v, normal_derivation Σ (nj_step Γ t v) -> u = v
  | _ => unit
  end.

Lemma normal_derivation_step_unique j (h : normal_derivation Σ j) :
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
    assert (hfull : normal_derivation Σ (nj_step Γ (tApp na sA sB A B f a)
        (tApp na sA sB A B f' a))) by now constructor.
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
      assert (hshort : normal_derivation Σ (nj_step Γ
          (mkApps (tFix mfix idx) (pre ++ a0 :: suf))
          (mkApps (tFix mfix idx) (pre ++ mk_app_annot a0.(aa_name)
             a0.(aa_sdom) a0.(aa_scod) a0.(aa_dom) a0.(aa_cod) a' :: suf))))
        by (eapply dn_fix_arg; eassumption).
      rw (IHh _ hshort) app_comm_cons app_assoc. symmetry. now rw mkApps_app.
Qed.

Lemma weak_head_step_unique Γ t u v :
  normal_derivation Σ (nj_step Γ t u) ->
  normal_derivation Σ (nj_step Γ t v) -> u = v.
Proof. intro h. exact (normal_derivation_step_unique _ h v). Qed.

(** * Weak-head reduction to a normal form is deterministic

    The second fact.  It is stated over the assumption that a weak-head
    normal form does not step, because that assumption is not available
    yet: it is proved only by the induction of the next section, which in
    turn uses this lemma.  On a value former the assumption is already
    discharged by [step_not_value_former], so what it really asks about is
    a neutral. *)
Definition whne_no_step : Type :=
  forall Γ t u, normal_derivation Σ (nj_whne Γ t) ->
    normal_derivation Σ (nj_step Γ t u) -> False.

Definition whnf_no_step : Type :=
  forall Γ t u, normal_derivation Σ (nj_whnf Γ t) ->
    normal_derivation Σ (nj_step Γ t u) -> False.

Lemma whnf_no_step_of_whne : whne_no_step -> whnf_no_step.
Proof.
  intros hne Γ t u h hs. depelim h; [now eapply hne|..].
  all: pose proof (step_not_value_former _ _ _ hs) as hv; discriminate hv.
Qed.

Definition red_whnf_property (j : normalization_judgment) : Type :=
  match j with
  | nj_red Γ t u =>
      normal_derivation Σ (nj_whnf Γ u) ->
      forall v, normal_derivation Σ (nj_red Γ t v) ->
        normal_derivation Σ (nj_whnf Γ v) -> u = v
  | _ => unit
  end.

Lemma normal_derivation_red_whnf (hnf : whnf_no_step) j
    (h : normal_derivation Σ j) : red_whnf_property j.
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
  normal_derivation Σ (nj_red Γ t u) -> normal_derivation Σ (nj_whnf Γ u) ->
  normal_derivation Σ (nj_red Γ t v) -> normal_derivation Σ (nj_whnf Γ v) ->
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
      (forall w, normal_derivation Σ (nj_step Γ u w) -> False) ->
      forall v, normal_derivation Σ (nj_red Γ t v) ->
      (forall w, normal_derivation Σ (nj_step Γ v w) -> False) -> u = v
  | _ => unit
  end.

Lemma normal_derivation_red_unique_local j
    (h : normal_derivation Σ j) : red_unique_local_property j.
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
  normal_derivation Σ (nj_red Γ t u) ->
  (forall w, normal_derivation Σ (nj_step Γ u w) -> False) ->
  normal_derivation Σ (nj_red Γ t v) ->
  (forall w, normal_derivation Σ (nj_step Γ v w) -> False) ->
  u = v.
Proof.
  intros h hu hv hnv.
  exact (normal_derivation_red_unique_local _ h hu v hv hnv).
Qed.

Lemma red_type_representative_unique_local Γ A X Y s s' :
  normal_derivation Σ (nj_red_type Γ A X s) ->
  (forall w, normal_derivation Σ (nj_step Γ X w) -> False) ->
  normal_derivation Σ (nj_red_type Γ A Y s') ->
  (forall w, normal_derivation Σ (nj_step Γ Y w) -> False) -> X = Y.
Proof.
  intros h hn h' hn'. depelim h. depelim h'.
  eapply red_whnf_unique_local; eassumption.
Qed.

Lemma red_term_representative_unique_local Γ t X Y A B s s' :
  normal_derivation Σ (nj_red_term Γ t X A s) ->
  (forall w, normal_derivation Σ (nj_step Γ X w) -> False) ->
  normal_derivation Σ (nj_red_term Γ t Y B s') ->
  (forall w, normal_derivation Σ (nj_step Γ Y w) -> False) -> X = Y.
Proof.
  intros h hn h' hn'. depelim h. depelim h'.
  eapply red_whnf_unique_local; eassumption.
Qed.

Lemma red_type_representative_unique_of_no_step (hnf : whnf_no_step)
    Γ A X Y s s' :
  normal_derivation Σ (nj_red_type Γ A X s) ->
  normal_derivation Σ (nj_red_type Γ A Y s') -> X = Y.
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
Lemma red_from_sort {Γ s X} :
  normal_derivation Σ (nj_red Γ (tSort s) X) -> X = tSort s.
Proof.
  intro h. depelim h; [reflexivity|].
  exfalso. pose proof (step_not_value_former _ _ _ h1) as hv. discriminate hv.
Qed.

(** The weak-head normal form of a type, with the conversion to it read at
    the sort the type was normalized at.  Normalization is stated for a term
    at a type, so a type is normalized as a term at its sort, and the sort
    of a sort is never [sProp], which is what rules out the proof rule. *)
Lemma type_whnf_at {Γ A s} (hA : typing Σ Γ A (tSort s)) :
  ∑ A', normal_derivation Σ (nj_whnf Γ A') *
        cumulSpec0 typing Σ Γ Conv A A' (tSort s).
Proof.
  assert (hS : typing Σ Γ (tSort s) (tSort (Sort.super s))).
  { apply type_Sort; [exact (typing_wf_local hA)|exact (typing_wf_sort _ hA)]. }
  destruct (deep_type_normalization_in hA hS) as [nA [n hd]].
  destruct s; depelim hd.
  all: match goal with
       | H : normal_derivation Σ (nj_red_type _ (tSort _) _ _) |- _ =>
           depelim H
       end.
  all: match goal with
       | H : normal_derivation Σ (nj_red _ (tSort _) _) |- _ =>
           pose proof (red_from_sort H) as ->
       end.
  all: match goal with
       | H : normal_derivation Σ (nj_red_term _ _ _ _ _) |- _ => depelim H
       end.
  all: (exists t'; split; eassumption).
Qed.

(** Property 1 at a sort: a weak-head normal type convertible to a sort is
    one, and the two sorts are comparable. *)
Lemma whnf_conv_sort {Γ X s0 r} :
  normal_derivation Σ (nj_whnf Γ X) ->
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

    This is the one statement of the group that is not self-contained.
    [dn_whne_case_irrel] leaves an irrelevant case stuck because the two
    sides of its branch comparison have DIFFERENT normal forms, and
    [dn_iota_irrel] contracts the same node because they have the SAME one,
    so ruling that pair out is uniqueness of normal forms at a subterm.  It
    is a hypothesis here rather than a lemma because uniqueness needs this
    statement back, through determinism of weak-head reduction. *)
Definition TypeNormalUnique : Type :=
  forall Γ A nA mA s s',
    normal_derivation Σ (nj_type Γ A nA s) ->
    normal_derivation Σ (nj_type Γ A mA s') ->
    normal_form_eqb Σ nA mA = true.

Definition whne_step_property (j : normalization_judgment) : Type :=
  match j with
  | nj_whne Γ t => forall u, normal_derivation Σ (nj_step Γ t u) -> False
  | _ => unit
  end.

Lemma normal_derivation_whne_no_step (huniq : TypeNormalUnique) j
    (h : normal_derivation Σ j) : whne_step_property j.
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
    | W : normal_derivation Σ (nj_whne _ _) |- _ =>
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
    rw (ic_context_unique d0 d) (ic_left_unique d0 d) in hu1.
    rw (ic_context_unique d0 d) (ic_right_unique d0 d) in hu2.
    pose proof (huniq _ _ _ _ _ _ h1 hu1) as enl.
    pose proof (huniq _ _ _ _ _ _ h2 hu2) as enr.
    rw (normal_form_eqb_compat _ _ _ _ _ enl enr) in e. congruence.
Qed.

(** So the weak-head reduction of the previous section is deterministic as
    soon as uniqueness of type normal forms is available. *)
Corollary whne_no_step_of_unique (huniq : TypeNormalUnique) : whne_no_step.
Proof.
  intros Γ t u h hs. exact (normal_derivation_whne_no_step huniq _ h u hs).
Qed.

Corollary red_whnf_unique_of_unique (huniq : TypeNormalUnique) Γ t u v :
  normal_derivation Σ (nj_red Γ t u) -> normal_derivation Σ (nj_whnf Γ u) ->
  normal_derivation Σ (nj_red Γ t v) -> normal_derivation Σ (nj_whnf Γ v) ->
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
  normal_derivation Σ (nj_red_type Γ A X s) ->
  normal_derivation Σ (nj_red_type Γ A Y s') -> X = Y.
Proof.
  intros h h'. depelim h. depelim h'.
  eapply red_whnf_unique_of_unique; eassumption.
Qed.

Lemma red_term_representative_unique (huniq : TypeNormalUnique)
    Γ t X Y A B s s' :
  normal_derivation Σ (nj_red_term Γ t X A s) ->
  normal_derivation Σ (nj_red_term Γ t Y B s') -> X = Y.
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
  normal_derivation Σ (nj_type_whnf Γ (tSort s) n S) ->
  normal_derivation Σ (nj_type_whnf Γ (tSort s) m S') ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'. depelim h; depelim h'; try apply normal_form_eqb_refl.
  all: try (match goal with
       | H : normal_derivation Σ (nj_whne _ (tSort _)) |- _ =>
           pose proof (whne_not_value_former _ _ H) as hv;
           discriminate hv
       end).
Qed.

Lemma type_whnf_product_unique (huniq : TypeNormalUnique)
    Γ na sA sB A B n m S S' :
  normal_derivation Σ (nj_type_whnf Γ (tProd na sA sB A B) n S) ->
  normal_derivation Σ (nj_type_whnf Γ (tProd na sA sB A B) m S') ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'. depelim h; depelim h'.
  all: try (match goal with
       | H : normal_derivation Σ (nj_whne _ (tProd _ _ _ _ _)) |- _ =>
           pose proof (whne_not_value_former _ _ H) as hv;
           discriminate hv
       end).
  cbn [normal_form_eqb]. rw eqb_refl !normal_sort_eqb_refl.
  rw (huniq _ _ _ _ _ _ h1 h'1) (huniq _ _ _ _ _ _ h2 h'2).
  reflexivity.
Qed.

Definition ArgsNormalUnique : Type :=
  forall Γ args Δ n m,
    normal_derivation Σ (nj_args Γ args Δ n) ->
    normal_derivation Σ (nj_args Γ args Δ m) ->
    normal_form_eqb Σ n m = true.

Definition args_unique_property (j : normalization_judgment) : Type :=
  match j with
  | nj_args Γ args Δ n =>
      forall m, normal_derivation Σ (nj_args Γ args Δ m) ->
        normal_form_eqb Σ n m = true
  | _ => unit
  end.

Lemma normal_derivation_args_unique (hterm : DeepNormalUnique) j
    (h : normal_derivation Σ j) : args_unique_property j.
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
    normal_derivation Σ (nj_context Γ Δ n) ->
    normal_derivation Σ (nj_context Γ Δ m) ->
    normal_form_eqb Σ n m = true.

Definition context_unique_property (j : normalization_judgment) : Type :=
  match j with
  | nj_context Γ Δ n =>
      forall m, normal_derivation Σ (nj_context Γ Δ m) ->
        normal_form_eqb Σ n m = true
  | _ => unit
  end.

Lemma normal_derivation_context_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique) j
    (h : normal_derivation Σ j) : context_unique_property j.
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
    normal_derivation Σ (nj_branches Γ ci md id p k ctors brs n) ->
    normal_derivation Σ (nj_branches Γ ci md id p k ctors brs m) ->
    normal_form_eqb Σ n m = true.

Definition branches_unique_property (j : normalization_judgment) : Type :=
  match j with
  | nj_branches Γ ci md id p k ctors brs n =>
      forall m, normal_derivation Σ
        (nj_branches Γ ci md id p k ctors brs m) ->
        normal_form_eqb Σ n m = true
  | _ => unit
  end.

Lemma normal_derivation_branches_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique)
    (hctx : ContextNormalUnique) j (h : normal_derivation Σ j) :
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
    normal_derivation Σ (nj_mfix Γ Ξ defs n) ->
    normal_derivation Σ (nj_mfix Γ Ξ defs m) ->
    normal_form_eqb Σ n m = true.

Definition mfix_unique_property (j : normalization_judgment) : Type :=
  match j with
  | nj_mfix Γ Ξ defs n =>
      forall m, normal_derivation Σ (nj_mfix Γ Ξ defs m) ->
        normal_form_eqb Σ n m = true
  | _ => unit
  end.

Lemma normal_derivation_mfix_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique) j
    (h : normal_derivation Σ j) : mfix_unique_property j.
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
  normal_derivation Σ (nj_type_whnf Γ (tInd i u args) n S) ->
  normal_derivation Σ (nj_type_whnf Γ (tInd i u args) m S') ->
  normal_form_eqb Σ n m = true.
Proof.
  intros h h'. depelim h; depelim h'.
  all: try (match goal with
       | H : normal_derivation Σ (nj_whne _ (tInd _ _ _)) |- _ =>
           pose proof (whne_not_value_former _ _ H) as hv;
           discriminate hv
       end).
  pose proof d as dg. pose proof d0 as dg0.
  unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
  destruct (declared_inductive_inj dg dg0) as [<- <-].
  cbn [normal_form_eqb]. rw eqb_refl (normal_form_eqb_refl _ (normal_instance u)).
  exact (hargs _ _ _ _ _ h h').
Qed.

Definition NeutralNormalUnique : Type :=
  forall Γ t A B n m s s',
    normal_derivation Σ (nj_neutral Γ t n A s) ->
    normal_derivation Σ (nj_neutral Γ t m B s') ->
    normal_form_eqb Σ n m = true.

Definition type_unique_property (j : normalization_judgment) : Type :=
  match j with
  | nj_type Γ A n s =>
      forall m s', normal_derivation Σ (nj_type Γ A m s') ->
        normal_form_eqb Σ n m = true
  | nj_type_whnf Γ A n s =>
      forall m s', normal_derivation Σ (nj_type_whnf Γ A m s') ->
        normal_form_eqb Σ n m = true
  | _ => unit
  end.

Lemma normal_derivation_type_unique
    (hnf : whnf_no_step) (hterm : DeepNormalUnique)
    (hneutral : NeutralNormalUnique) j
    (h : normal_derivation Σ j) : type_unique_property j.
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
      | H : normal_derivation Σ (nj_whne _ _) |- _ =>
          pose proof (whne_not_value_former _ _ H) as hv
      end. discriminate hv.
    + exfalso. match goal with
      | H : normal_derivation Σ (nj_whne _ _) |- _ =>
          pose proof (whne_not_value_former _ _ H) as hv
      end. discriminate hv.
    + exfalso. match goal with
      | H : normal_derivation Σ (nj_whne _ _) |- _ =>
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

Definition spine_nil_form_property (j : normalization_judgment) : Type :=
  match j with
  | nj_spine _ _ [] n _ => n = nfNil
  | _ => unit
  end.

Lemma normal_derivation_spine_nil_form j (h : normal_derivation Σ j) :
    spine_nil_form_property j.
Proof.
  induction h; cbn [spine_nil_form_property] in *; try exact tt.
  - reflexivity.
  - exact IHh2.
Qed.

Definition SpineNormalUnique : Type :=
  forall Γ T args n m X Y,
    normal_derivation Σ (nj_spine Γ T args n X) ->
    normal_derivation Σ (nj_spine Γ T args m Y) ->
    normal_form_eqb Σ n m = true.

Definition spine_unique_property (j : normalization_judgment) : Type :=
  match j with
  | nj_spine Γ T args n X =>
      forall m Y, normal_derivation Σ (nj_spine Γ T args m Y) ->
        normal_form_eqb Σ n m = true
  | _ => unit
  end.

Lemma normal_derivation_spine_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique) j
    (h : normal_derivation Σ j) : spine_unique_property j.
Proof.
  induction h; cbn [spine_unique_property] in *; try exact tt.
  - intros m Y hm. pose proof (normal_derivation_spine_nil_form _ hm) as ->.
    apply normal_form_eqb_refl.
  - intros m Y hm. depelim hm.
    + cbn [normal_form_eqb]. rw !eqb_refl !normal_sort_eqb_refl.
      rw (htype _ _ _ _ _ _ h1 hm1) (htype _ _ _ _ _ _ h2 hm2)
         (hterm _ _ _ _ _ _ _ _ _ h3 hm3) (IHh4 _ _ hm4).
      reflexivity.
    + exfalso. pose proof (step_not_value_former _ _ _ hm1) as hv.
      discriminate hv.
  - intros m Y hm. depelim hm.
    + pose proof (normal_derivation_spine_nil_form _ h2) as ->.
      apply normal_form_eqb_refl.
    + exfalso. pose proof (step_not_value_former _ _ _ h1) as hv.
      discriminate hv.
    + rw (weak_head_step_unique _ _ _ _ h1 hm1) in IHh2.
      exact (IHh2 _ _ hm2).
Qed.

Lemma spine_unique_of_type_term_unique
    (htype : TypeNormalUnique) (hterm : DeepNormalUnique) : SpineNormalUnique.
Proof.
  intros Γ T args n m X Y h hm.
  exact (normal_derivation_spine_unique htype hterm _ h m Y hm).
Qed.

(** Getting there goes through "a weak-head normal form does not step", and
    that statement is NOT a corollary of determinism: it has to be proved
    together with uniqueness, in one induction over [normal_derivation].

    The reason is a single pair of rules.  [dn_whne_case_irrel] leaves an
    irrelevant case stuck because the two sides of its branch comparison
    have normal forms that [normal_form_eqb] separates, and [dn_iota_irrel]
    contracts the same node because they have normal forms it identifies.
    Ruling that out means knowing that [ic_left] and [ic_right] have ONE
    normal form up to the comparison, which is uniqueness at a subterm.
    [ic_left_unique] and [ic_right_unique] supply the other half, that the
    two rules are comparing the same two terms, and
    [normal_form_eqb_compat] then turns the two verdicts into one. *)

End Complete.
