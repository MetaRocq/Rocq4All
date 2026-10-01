(* Distributed under the terms of the MIT license. *)
(** Determinism of the COMPUTATIONAL weak head step.

    [PCUICNormalComplete] proves the same facts for the typing-certified
    relation.  Its proofs read a certificate's typing premises in one place
    only, the relevance of a fixpoint's recursive argument; the computational
    rules record that relevance on the ANNOTATION instead, so everything here
    is syntactic.  No typing judgment appears, and [wf] is needed only where
    two declarations of one inductive have to be identified.

    This is the first of the two facts the irrelevant iota guard of
    [PCUICComputationalNormalSound] needs: with it, the normal form a
    computational rule records is the one normalization produces, and the
    certified comparison soundness transfers.  See [TO_REVIEW.md].

    Two layers are here, the step and the reduction to a weak head normal
    form.  What remains of the port is the simultaneous uniqueness induction,
    which is where [DeepNormalizationIn] and [Property1] enter even on the
    certificate side.

    [value_former], [head_cofix], the two tactics, [relevance_absurd] and the
    [irrelevant_case_data] uniqueness lemmas are stated here AND in
    [PCUICNormalComplete].  They are about the syntax and the declarations, not
    about either relation, and they sit inside that file's certificate section,
    so sharing them now would mean editing it in several places for no gain.
    The right moment to remove the duplication is when the port is finished,
    because the certificate facts will then follow from the computational ones
    and far more than this will go. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
  PCUICTyping PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** * Values do not step

    Every case of the determinism analysis needs to know that a contraction
    rule and a congruence rule cannot both apply, and each time the reason is
    the same: the congruence asks a subterm to step, and the subterm the
    contraction matched on is a value. *)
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

Definition head_cofix (t : term) : bool :=
  match head t with tCoFix _ _ => true | _ => false end.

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

(** Two cofixpoint unfoldings of one scrutinee: align the spines, and the two
    [unfold_cofix] equations then agree. *)
Ltac cofix_spine_inj :=
  match goal with
  | H : mkApps (tCoFix _ _) _ = mkApps (tCoFix _ _) _ |- _ =>
      apply mkApps_notApp_inj in H as [he <-]; [| reflexivity | reflexivity];
      noconf he
  end.

Section StepValues.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma step_not_value_former Γ t u :
  whred1 Σ Γ t u -> value_former t = false.
Proof.
  intro h. depelim h; try reflexivity; apply value_former_mkApps_fix.
Qed.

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

(** A weak-head neutral satisfies the same two facts as a term that steps. *)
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

    Nothing stops [dn_step_app] from stepping the function of a fixpoint
    application, so a fix redex with a nonempty spine steps both by
    contracting the whole spine and by contracting the shorter one and
    reapplying the last argument.  The two reducts agree, but only through
    [mkApps f (l ++ [x]) = mkApp x (mkApps f l)], so this is a computation and
    not a discrimination.  The same induction yields the fact that makes the
    recursion terminate: the spine is always longer than [narg]. *)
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

(** The companion statement for the other fixpoint rule.  Uniqueness of the
    inner step is taken as a hypothesis: in the determinism proof below it is
    exactly the induction hypothesis. *)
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
    + exfalso.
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

(** A contraction and the congruence below it never both apply: the congruence
    asks the very subterm the contraction matched on to step, and that subterm
    is a value, or a cofixpoint applied to a spine. *)
Ltac step_absurd :=
  exfalso;
  match goal with
  | H : normal_derivation _ (nj_step _ (mkApps (tCoFix _ _) _) _) |- _ =>
      exact (step_not_mkApps_cofix _ _ _ _ _ H)
  | H : normal_derivation _ (nj_step _ _ _) |- _ =>
      pose proof (step_not_value_former _ _ _ H) as hvf; discriminate hvf
  end.

Section Determinism.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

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

(** An [irrelevant_case_data] is not a proposition, but the four components the
    record derives everything from are a function of the node. *)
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
  assert (eBr : ic_branch d = ic_branch d')
    by (pose proof (eq_trans (eq_sym eb) eb') as ee; now injection ee).
  now repeat split.
Qed.

Lemma ic_reduct_unique {Γ ci p c brs}
    (d d' : irrelevant_case_data Σ Γ ci p c brs) :
  ic_reduct d = ic_reduct d'.
Proof.
  destruct (ic_components_unique d d') as [[[eMd eId] eCd] eBr].
  unfold ic_reduct. rw eMd eCd eBr. reflexivity.
Qed.

(** The two case contractions never both apply. *)
Ltac relevance_clash :=
  exfalso;
  match goal with
  | Hd : declared_inductive _ _ _ ?id, Hr : ind_relevance ?id = Relevant,
    D : irrelevant_case_data _ _ _ _ _ _ |- _ =>
      exact (relevance_absurd Hd (ic_declared D) Hr (ic_relevance D))
  end.

(** * A weak head step is deterministic *)
Definition step_unique_property (j : normalization_judgment) : Type :=
  match j with
  | nj_step Γ t u => forall v, whred1 Σ Γ t v -> u = v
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
  all: try (now f_equal; congruence).
  all: try (now f_equal; eauto).
  all: try (now apply ic_reduct_unique).
  all: try (now cofix_spine_inj; f_equal; congruence).
  - (* two unfoldings of one constant *)
    pose proof d as dg. pose proof d0 as dg0.
    unshelve eapply declared_constant_to_gen in dg, dg0; tea.
    rw (declared_constant_inj _ _ dg dg0) in e. rw e in e0. now noconf e0.
  - (* the application congruence against the fixpoint contraction *)
    assert (hfull : whred1 Σ Γ (tApp na sA sB A B f a)
        (tApp na sA sB A B f' a)) by now constructor.
    exact (snd (normal_derivation_step_fix _ hfull _ _ _ _ _ H e) e0).
  - (* the application congruence against the argument congruence *)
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

Theorem weak_head_step_unique Γ t u v :
  whred1 Σ Γ t u -> whred1 Σ Γ t v -> u = v.
Proof. intro h. exact (normal_derivation_step_unique _ h v). Qed.

(** * Weak head reduction to a normal form is deterministic

    Stated over the assumption that a weak head normal form does not step,
    because that assumption is not available at this stage: it is proved by the
    simultaneous uniqueness induction, which in turn uses this lemma.  On a
    value former the assumption is already discharged by
    [step_not_value_former], so what it really asks about is a neutral. *)
Definition whne_no_step : Type :=
  forall Γ t u, whne Σ Γ t -> whred1 Σ Γ t u -> False.

Definition whnf_no_step : Type :=
  forall Γ t u, whnf Σ Γ t -> whred1 Σ Γ t u -> False.

Lemma whnf_no_step_of_whne : whne_no_step -> whnf_no_step.
Proof.
  intros hne Γ t u h hs. depelim h; [now eapply hne|..].
  all: try (pose proof (step_not_value_former _ _ _ hs) as hv; discriminate hv).
  (* a cofixpoint applied to a spine is weak head normal without being a value
     former, and it is the head that rules a step out there *)
  exact (step_not_mkApps_cofix _ _ _ _ _ hs).
Qed.

Definition red_whnf_property (j : normalization_judgment) : Type :=
  match j with
  | nj_red Γ t u =>
      whnf Σ Γ u -> forall v, whred Σ Γ t v -> whnf Σ Γ v -> u = v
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
  whred Σ Γ t u -> whnf Σ Γ u -> whred Σ Γ t v -> whnf Σ Γ v -> u = v.
Proof.
  intros h hw h' hw'.
  exact (normal_derivation_red_whnf hnf _ h hw v h' hw').
Qed.

(** The local form the simultaneous uniqueness induction needs: it knows that
    its own two endpoints cannot step, before [whnf_no_step] holds of every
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
  whred Σ Γ t u -> (forall w, whred1 Σ Γ u w -> False) ->
  whred Σ Γ t v -> (forall w, whred1 Σ Γ v w -> False) -> u = v.
Proof.
  intros h hu hv hnv.
  exact (normal_derivation_red_unique_local _ h hu v hv hnv).
Qed.

Lemma red_type_representative_unique_local Γ A X Y s s' :
  deep_red_type Σ Γ A X s -> (forall w, whred1 Σ Γ X w -> False) ->
  deep_red_type Σ Γ A Y s' -> (forall w, whred1 Σ Γ Y w -> False) -> X = Y.
Proof.
  intros h hn h' hn'. depelim h. depelim h'.
  eapply red_whnf_unique_local; eassumption.
Qed.

Lemma red_term_representative_unique_local Γ t X Y A B s s' :
  deep_red_term Σ Γ t X A s -> (forall w, whred1 Σ Γ X w -> False) ->
  deep_red_term Σ Γ t Y B s' -> (forall w, whred1 Σ Γ Y w -> False) -> X = Y.
Proof.
  intros h hn h' hn'. depelim h. depelim h'.
  eapply red_whnf_unique_local; eassumption.
Qed.

Lemma red_type_representative_unique_of_no_step (hnf : whnf_no_step)
    Γ A X Y s s' :
  deep_red_type Σ Γ A X s -> deep_red_type Σ Γ A Y s' -> X = Y.
Proof.
  intros h h'. depelim h. depelim h'.
  eapply red_whnf_unique; eassumption.
Qed.

End Determinism.

Print Assumptions weak_head_step_unique.
