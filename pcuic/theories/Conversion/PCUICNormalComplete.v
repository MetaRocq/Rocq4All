(* Distributed under the terms of the MIT license. *)
(** Completeness of the deep comparison: the converse of
    [deep_normal_comparison_sound]. *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICGlobalEnv.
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

Ltac fix_head_absurd :=
  match goal with
  | H : _ = mkApps (tFix _ _) _ |- _ =>
      apply (f_equal head) in H; rw head_mkApps in H; cbn in H; discriminate H
  end.

Lemma normal_derivation_step_fix j (h : normal_derivation Σ j) :
  fix_step_property j.
Proof.
  induction h; cbn [fix_step_property] in *; try exact tt.
  all: intros mfix' idx' args' narg' fn' hargs hunf.
  all: try fix_head_absurd.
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
  all: try fix_head_absurd.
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

End StepValues.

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

(** * Two facts the induction rests on, to be PROVED here and not assumed *)

(** A weak-head step is deterministic.  Every reduction rule of the
    conversion contracts a redex, and the normalization of that redex begins
    by contracting it too, so the two meet as soon as the two contractions
    agree.

    The rules overlap only apparently.  A congruence step asks its subterm to
    step, and none of the values a contraction rule matches on does; the two
    case contractions are told apart by the relevance of the declared
    inductive, which [dn_iota] fixes to [Relevant] and [irrelevant_case_data]
    to [Irrelevant], so identifying the two declarations needs [wf]. *)
Definition WeakHeadStepUnique : Type :=
  forall Γ t u v,
    normal_derivation Σ (nj_step Γ t u) ->
    normal_derivation Σ (nj_step Γ t v) ->
    u = v.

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

(** Two applications of one contraction to a single node agree, because the
    data each carries is a function of the node.  For an irrelevant case
    that is not immediate: the reduct is built from the declared block, its
    constructor and the branch, and the record pins all three. *)
Lemma ic_reduct_unique {Γ ci p c brs}
    (d d' : irrelevant_case_data Σ Γ ci p c brs) :
  ic_reduct d = ic_reduct d'.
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
  unfold ic_reduct. rw -eMd eCd eBr. reflexivity.
Qed.

(** Inducting on the first derivation and inverting the second leaves, after
    [step_not_value_former] and the head argument above have run, five kinds
    of goal, and nothing else:

    - two applications of ONE rule, where a lookup decides the reduct:
      [nth_error] of the context, of the constants, of the branches or of the
      constructor's arguments;
    - a contraction against the congruence below it, at a scrutinee of the
      form [mkApps (tCoFix mfix idx) args].  A cofixpoint applied to a spine
      does not step, but unlike the value formers this needs an induction on
      the spine, since with a nonempty one the term IS an application;
    - the relevant case rules against the irrelevant one, told apart by
      [ind_relevance] once [declared_inductive_inj] identifies the two
      declarations, which is where [wf] enters;
    - two spines with the same head, where [mkApps_notApp_inj] aligns them;
    - two [irrelevant_case_data] for one node, whose reducts must agree.
      [declared_inductive_inj] identifies the declarations and
      [ic_one_constructor] and [ic_one_branch] then pin the constructor and
      the branch, so [ic_reduct] is a function of the node after all. *)

(** A term has at most one deep normal form, up to the comparison.  Needed at
    [cumul_Refl], where the two derivations normalize the same term, and at
    every congruence, where a component's two normalizations are not the ones
    the induction picked.  The choices in a normalization are the reduction
    it begins with, which the previous statement pins down, and the sort and
    type form it is read at, which unicity of typing pins down. *)
Definition DeepNormalUnique : Type :=
  forall Γ t A n m nA mA s s',
    deep_normal Σ Γ t n A nA s ->
    deep_normal Σ Γ t m A mA s' ->
    normal_form_eqb Σ n m = true.

End Complete.
