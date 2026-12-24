(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List Bool.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICGuardSpecification
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction.
From MetaRocq.PCUIC Require PCUICChainCollapse.
From MetaRocq.PCUIC Require Import PCUICWfUniverses.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionSplitNeutrals.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedRelevance UntypedConversionGraph
  UntypedConversionSoundness UntypedLocalSoundness UntypedConversionStepSoundness UntypedNeutralSoundness
  UntypedCaseAssembly UntypedSource OracleWhnfStatement OracleWhnfEvaluator.
From MetaRocq.Template Require Ast.
From MetaRocq.UntypedSafeChecker Require Import OracleWhnfAtoms OracleWhnfApp OracleWhnfSoundness.
From MetaRocq.SafeChecker Require Import TemplateConversionDeltaFreeSoundness TemplateConversionEnvironmentModel.
From MetaRocq.SafeChecker Require TemplateLNSameHeadShortcut.
From MetaRocq.SafeChecker Require Import TemplateLNKernelSubstitution.
Import TemplateLNSameHeadShortcut.TemplateLNSameHeadShortcut.

(** A bounded positive conversion test. Keep definitions folded in the core
    evaluator, then choose one delta move by the two head priorities.
    Only a successful test may replace the ordinary conversion search. *)
Module FastConversion.

(** Fixed for a process. Both choices are covered by the proofs below.
    Direct mode compares arguments before unfolding shared projections. *)
Definition direct : bool := false.
Global Opaque direct.

Definition cache : Type := unit.
Definition remember (_ : cache) (_ : nat) (_ : Ast.Env.context)
    (_ _ : Ast.term) (run : unit -> bool) := run tt.
(** A declaration fixes both the unfolding policy and the universe
    comparison. The extraction keeps separate tables for the folded
    core and one-head delta, including unchanged results. *)
Definition remember_head (_ : Ast.Env.global_declarations)
    (_ : template_universe_comparison) (_ : bool) (_ : Ast.Env.context)
    (_ : Ast.term) (run : unit -> Ast.term) := run tt.

Definition attempt (_ : Ast.Env.global_declarations)
    (_ : template_universe_comparison) (run : cache -> bool) :
    { answer : bool | answer = true -> run tt = true } :=
  @exist bool (fun answer => answer = true -> run tt = true) (run tt) (fun done => done).

Inductive move := finish | left_only | right_only | both.
Definition plan (x y : option (bool * nat)) :=
  match x, y with
  | None, None => finish
  | Some _, None => left_only
  | None, Some _ => right_only
  | Some a, Some b =>
      if prefer_right_delta a b then right_only
      else if prefer_right_delta b a then left_only else both
  end.

Section Algorithm.
Context (ds : Ast.Env.global_declarations) (us : template_universe_comparison).

(** A saturated projection can discard most of the receiver. If
    the field itself takes arguments, compare those first when the
    parameters and receiver coincide and the operands have matching
    heads. As in the fast checker this only schedules reduction. *)
Fixpoint matching_operands (xs ys : list Ast.term) :=
  match xs, ys with
  | [], [] => true
  | x :: xs, y :: ys =>
      (TemplateSyntaxEquality.eqb_template_term x y || same_spine_head x y) &&
      matching_operands xs ys
  | _, _ => false
  end.

Fixpoint projected_field (same : bool) (xs ys : list Ast.term) (body : Ast.term)
    {struct body} :=
  match body with
  | Ast.tLambda _ _ b =>
      match xs, ys with
      | x :: xs, y :: ys =>
          projected_field (same && TemplateSyntaxEquality.eqb_template_term x y) xs ys b
      | _, _ => false
      end
  | Ast.tCast b _ _ => projected_field same xs ys b
  | Ast.tProj _ (Ast.tRel _) =>
      match xs with [] => true | _ => negb (same && matching_operands xs ys) end
  | _ => false
  end.

Definition prefer_projection t u :=
  match t, u with
  | Ast.tApp (Ast.tConst k _) xs, Ast.tApp _ ys =>
      match template_lookup ds k with
      | Some (Ast.Env.ConstantDecl cb) =>
          match cb.(Ast.Env.cst_body) with
          | Some body => projected_field true xs ys body
          | None => false
          end
      | _ => false
      end
  | _, _ => false
  end.

Definition name t :=
  match t with Ast.tConst k _ => Some k | _ => spine_constant t end.

(** If two record projections have the same field, expose the record
    on one side while retaining the other record's head. Always compare
    the resulting terms in the original order. *)
Definition projection_target t other :=
  match t, other with
  | Ast.tProj p x, Ast.tProj q y =>
    match name x, name y with
    | Some k, Some l =>
      if ReflectEq.eqb p q && negb (ReflectEq.eqb k l) then Some l else None
    | _, _ => None
    end
  | _, _ => None
  end.

Definition align_projection Γ t other :=
  match projection_target t other with
  | Some l =>
    match guarded_eval ds us (fun c => ReflectEq.eqb c l) 96 Γ t with
    | Some w => w
    | None => t
    end
  | None => t
  end.

(** A constructor against a neutral record can be compared field by
    field even when the neutral term has no constant head. Let the
    untyped kernel determine whether record eta applies and generate
    the projection obligations. *)
Definition constructor_spine t :=
  match t with Ast.tApp (Ast.tConstruct _ _ _) _ => true | _ => false end.

(** A stuck match may hide a variable or a projection when its
    scrutinee is a folded definition. When both sides are blocked
    computations, let ordinary conversion choose the next step. *)
Definition retry_application t other :=
  match t with
  | Ast.tApp (Ast.tConst name instance) args =>
      constructor_spine other ||
      match TemplateLNKernelSubstitution.quotient_eliminator ds us name instance with
      | Some n => Nat.ltb n (length args)
      | None => false
      end
  | _ => false
  end.

(** Retry a blocked projection or eliminator only after congruence and
    delta reduction have declined. For a case, expose the scrutinee
    only against a variable or a projection. *)
Definition retry_shape t other :=
  match t with
  | Ast.tProj _ _ | Ast.tApp (Ast.tProj _ _) _ => true
  | Ast.tCase _ _ _ _ | Ast.tApp (Ast.tCase _ _ _ _) _ =>
    match other with
    | Ast.tRel _ | Ast.tProj _ _ | Ast.tApp (Ast.tProj _ _) _ => true
    | _ => false
    end
  | _ => retry_application t other
  end.

Definition retry_against Γ t other :=
  if retry_shape t other then
    match guarded_eval ds us (fun _ => false) 128 Γ t with
    | Some w => w
    | None => t
    end
  else t.

Definition retry (cmp : Ast.Env.context -> Ast.term -> Ast.term -> bool) Γ t u :=
  let y := align_projection Γ u t in
  (negb (eqb_template_term y u) && cmp Γ t y) ||
  (let x := align_projection Γ t u in
   negb (eqb_template_term x t) && cmp Γ x u) ||
  (let x := retry_against Γ t u in let y := retry_against Γ u t in
   negb (eqb_template_term x t && eqb_template_term y u) && cmp Γ x y).

Definition compare_sorts cmp Γ t u :=
  match t, u with
  | Ast.tSort _, Ast.tSort _ =>
    answered_true (field_tree ds us cmp (Untyped.head_step ds us Γ t u))
  | _, _ => false
  end.

Definition priority t :=
  match name t with
  | None => None
  | Some k =>
      match template_lookup ds k with
      | Some (Ast.Env.ConstantDecl cb) =>
          match cb.(Ast.Env.cst_body) with
          | Some _ => Some (cb.(Ast.Env.cst_abbrev), cb.(Ast.Env.cst_height))
          | None => None
          end
      | _ => None
      end
  end.

(** Expose a constructor only for the scrutinee of a projection or case.
    The same step also requests the selected field or branch, which must
    resume folded evaluation. An application can have such a head. *)
Definition folded := guarded_eval ds us (fun _ => true) 80.

Definition scrutinize c Γ t :=
  if eqb_template_term t c then guarded_eval ds us (fun _ => false) 80 Γ t
  else folded Γ t.

Definition head_core Γ t :=
  match t with
  | Ast.tCase _ _ c _ | Ast.tProj _ c => guarded_step ds us (scrutinize c) Γ t
  | _ => folded Γ t
  end.

Definition application_head f Γ t :=
  if eqb_template_term t f then head_core Γ t else folded Γ t.

Definition core Γ t :=
  match t with
  | Ast.tApp ((Ast.tProj _ _ | Ast.tCase _ _ _ _) as f) _ =>
      guarded_step ds us (application_head f) Γ t
  | _ => head_core Γ t
  end.

Definition whnf_core Γ t :=
  remember_head ds us false Γ t (fun _ =>
  match t with
  | Ast.tRel _ | Ast.tLetIn _ _ _ _ | Ast.tCast _ _ _
  | Ast.tCase _ _ _ _ | Ast.tProj _ _ | Ast.tApp _ _ =>
      match core Γ t with Some w => w | None => t end
  | _ => t
  end).

Definition delta Γ t :=
  remember_head ds us true Γ t (fun _ =>
  match name t with
  | Some k =>
      match unfold_head ds us k 80 Γ t with Some w => w | None => t end
  | None => t
  end).

(** A function eta step opens the body in its typed binder context.
    For records the head rule infers the carrier and checks eta eligibility.
    Return the resulting body and field comparisons to the same loop. *)
Definition eta_shape t :=
  match t with
  | Ast.tLambda _ _ _ | Ast.tConstruct _ _ _
  | Ast.tApp (Ast.tConstruct _ _ _) _ => true
  | _ => false
  end.

Definition eta cmp Γ t u :=
  (eta_shape t || eta_shape u) &&
  answered_true (field_tree ds us cmp (Untyped.head_step ds us Γ t u)).

Definition quick cmp Γ t u :=
  eqb_template_term t u || lambda_with ds us cmp Γ t u ||
  product_with ds us cmp Γ t u.

Definition ordered (unfold_first : bool) (same reduce : unit -> bool) :=
  if unfold_first then reduce tt || same tt else same tt || reduce tt.

Variable projection_first : Ast.term -> Ast.term -> bool.

Definition lazy_delta (cmp : Ast.Env.context -> Ast.term -> Ast.term -> bool) Γ t u :=
  let advance x y :=
    negb (eqb_template_term x t && eqb_template_term y u) && cmp Γ x y in
  let l := priority t in
  match plan l (priority u) with
  | finish => neutral_with ds us cmp Γ t u || eta cmp Γ t u
  | left_only => advance (delta Γ t) u
  | right_only => advance t (delta Γ u)
  | both =>
      let reduce _ := advance (delta Γ t) (delta Γ u) in
      if same_spine_head t u then
        (* On a tie use the projection policy. An abbreviation has
           priority over a different ordinary definition, but two
           occurrences of the same abbreviation may agree by congruence. *)
        ordered (projection_first t u)
          (fun _ => neutral_with ds us cmp Γ t u) reduce
      else reduce tt
  end.

Fixpoint deq (c : cache) (fuel : nat) Γ t u :=
  remember c fuel Γ t u (fun _ =>
    (if direct then template_partial_shortcut t u else eqb_template_term t u) ||
    proof_argument ds Γ t ||
    match fuel with
    | 0 => false
    | S n =>
        let cmp := deq c n in
        let x := whnf_core Γ t in let y := whnf_core Γ u in
        quick cmp Γ x y || (direct && compare_sorts cmp Γ x y) ||
        lazy_delta cmp Γ x y || (direct && retry cmp Γ x y)
    end).

End Algorithm.

(** Reducing a projection before testing congruence can force reduction
    of a large record even when all of its arguments agree. *)
Definition ordering ds :=
  if direct then fun _ _ : Ast.term => false else prefer_projection ds.

(** All clients use the same projection ordering. A cached comparison
    is specific to the ordered pair, context and remaining depth. *)
Definition try_conversion ds us Γ t u :=
  proj1_sig (attempt ds us (fun c => deq ds us (ordering ds) c 96 Γ t u)).
Section Soundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst Σ)) = Some declarations).
Local Abbreviation universes := (template_universes Σ).
Lemma align_projection_sound Γ t other :
  whnf_sound (Σ := Σ) Γ t (Some (align_projection declarations universes Γ t other)).
Proof.
  unfold align_projection.
  destruct (projection_target t other) as [l|]; [|apply unchanged_sound].
  destruct (guarded_eval declarations universes _ _ Γ t) as [w|] eqn:run.
  - rewrite <- run. exact (proj1 (guarded_eval_sound wfΣ hInj hHeads hNorm hComparison translated _ _ Γ t)).
  - apply unchanged_sound.
Qed.

Lemma retry_against_sound Γ t other :
  whnf_sound (Σ := Σ) Γ t (Some (retry_against declarations universes Γ t other)).
Proof.
  unfold retry_against.
  destruct (retry_shape _ _ _ _); [|apply unchanged_sound].
  destruct (guarded_eval declarations universes _ _ Γ t) as [w|] eqn:run; [|apply unchanged_sound].
  rewrite <- run. exact (proj1 (guarded_eval_sound wfΣ hInj hHeads hNorm hComparison translated _ _ Γ t)).
Qed.

Lemma retry_sound cmp
    (ok : forall Γ t u, cmp Γ t u = true -> comparison_sound (Σ := Σ) Γ t u (Some true))
    Γ t u :
    retry declarations universes cmp Γ t u = true ->
    comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  unfold retry. rewrite !orb_true_iff, !andb_true_iff.
  intros [[[_ right]|[_ left]]|[_ both]].
  - exact (reducts_sound wfΣ hInj hNorm hComparison _ _ _ _ _
      (unchanged_sound _ _) (align_projection_sound Γ u t) (ok _ _ _ right)).
  - exact (reducts_sound wfΣ hInj hNorm hComparison _ _ _ _ _
      (align_projection_sound Γ t u) (unchanged_sound _ _) (ok _ _ _ left)).
  - exact (reducts_sound wfΣ hInj hNorm hComparison _ _ _ _ _
      (retry_against_sound Γ t u) (retry_against_sound Γ u t) (ok _ _ _ both)).
Qed.

Lemma compare_sorts_sound cmp
    (ok : forall Γ t u, cmp Γ t u = true -> comparison_sound (Σ := Σ) Γ t u (Some true))
    Γ t u :
    compare_sorts declarations universes cmp Γ t u = true ->
    comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  unfold compare_sorts. destruct t, u; try discriminate.
  intro compared.
  destruct (field_tree _ _ _ _) as [[[|]|]|] eqn:run; try discriminate compared.
  eapply (head_step_sound wfΣ hInj hHeads hNorm hComparison
    (completed_untyped_source wfΣ hInj hHeads hNorm hComparison declarations translated)).
  eapply field_tree_sound; eassumption.
Qed.

Lemma eta_sound cmp
    (ok : forall Γ t u, cmp Γ t u = true -> comparison_sound (Σ := Σ) Γ t u (Some true))
    Γ t u :
  eta declarations universes cmp Γ t u = true ->
  comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  unfold eta. rewrite andb_true_iff. intros [_ compared].
  destruct (field_tree _ _ _ _) as [[[|]|]|] eqn:run; try discriminate compared.
  eapply (head_step_sound wfΣ hInj hHeads hNorm hComparison
    (completed_untyped_source wfΣ hInj hHeads hNorm hComparison declarations translated)).
  eapply field_tree_sound; eassumption.
Qed.

Local Lemma folded_sound : eval_sound (Σ := Σ) (folded declarations universes).
Proof. exact (guarded_eval_sound wfΣ hInj hHeads hNorm hComparison translated _ _). Qed.

Local Lemma scrutinize_sound c :
    eval_sound (Σ := Σ) (scrutinize declarations universes c).
Proof.
  intros Γ t. unfold scrutinize. destruct (eqb_template_term t c).
  - exact (guarded_eval_sound wfΣ hInj hHeads hNorm hComparison translated _ _ Γ t).
  - exact (folded_sound Γ t).
Qed.

Local Lemma head_core_sound : eval_sound (Σ := Σ) (head_core declarations universes).
Proof.
  intros Γ t. destruct t; try exact (folded_sound Γ _).
  all: split; [exact (TemplateLNSameHeadShortcut.TemplateLNSameHeadShortcut.guarded_step_sound
    wfΣ hInj hHeads hNorm hComparison translated _ (scrutinize_sound _) Γ _)|exact I].
Qed.

Local Lemma application_head_sound f :
    eval_sound (Σ := Σ) (application_head declarations universes f).
Proof.
  intros Γ t. unfold application_head. destruct (eqb_template_term t f).
  - exact (head_core_sound Γ t).
  - exact (folded_sound Γ t).
Qed.

Local Lemma core_step_sound Γ t :
    whnf_sound (Σ := Σ) Γ t (core declarations universes Γ t).
Proof.
  destruct t; try exact (proj1 (head_core_sound Γ _)).
  destruct t; try exact (proj1 (head_core_sound Γ _)).
  all: exact (TemplateLNSameHeadShortcut.TemplateLNSameHeadShortcut.guarded_step_sound
    wfΣ hInj hHeads hNorm hComparison translated _ (application_head_sound _) Γ _).
Qed.

Lemma core_sound Γ t :
  whnf_sound (Σ := Σ) Γ t (Some (whnf_core declarations universes Γ t)).
Proof.
  assert (safe : whnf_sound (Σ := Σ) Γ t
    (Some (match core declarations universes Γ t with Some w => w | None => t end))).
  { destruct (core declarations universes Γ t) as [w|] eqn:run.
    - rewrite <- run. exact (core_step_sound Γ t).
    - apply unchanged_sound. }
  destruct t; first [exact safe | apply unchanged_sound].
Qed.

Lemma delta_sound Γ t :
  whnf_sound (Σ := Σ) Γ t (Some (delta declarations universes Γ t)).
Proof.
  unfold delta, remember_head. destruct (name t) as [k|]; [|apply unchanged_sound].
  destruct (unfold_head declarations universes k 80 Γ t) as [w|] eqn:run.
  - rewrite <- run. exact (proj1 (unfold_head_sound wfΣ hInj hHeads hNorm translated k 80 Γ t)).
  - apply unchanged_sound.
Qed.

Lemma same_sound Γ t u : eqb_template_term t u = true ->
  comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  intro same. apply (shortcut_sound wfΣ hInj hHeads hNorm hComparison).
  destruct t; cbn [template_partial_shortcut]; now rewrite same.
Qed.

Section Ordering.
Variable prefer : Ast.term -> Ast.term -> bool.

Lemma lazy_delta_sound cmp
    (ok : forall Γ t u, cmp Γ t u = true -> comparison_sound (Σ := Σ) Γ t u (Some true))
    Γ t u :
    lazy_delta declarations universes prefer cmp Γ t u = true ->
    comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  pose proof (neutral_with_sound wfΣ hInj hHeads hNorm hComparison translated cmp ok Γ t u) as neutral.
  unfold lazy_delta. destruct (plan _ _).
  - rewrite orb_true_iff. intros [h|h]; [exact (neutral h)|exact (eta_sound cmp ok Γ t u h)].
  - rewrite andb_true_iff. intros [_ h].
    exact (reducts_sound wfΣ hInj hNorm hComparison _ _ _ _ _
      (delta_sound Γ t) (unchanged_sound _ _) (ok _ _ _ h)).
  - rewrite andb_true_iff. intros [_ h].
    exact (reducts_sound wfΣ hInj hNorm hComparison _ _ _ _ _
      (unchanged_sound _ _) (delta_sound Γ u) (ok _ _ _ h)).
  - destruct (same_spine_head t u).
    + unfold ordered. destruct (prefer t u);
        rewrite orb_true_iff; intros [h|h]; try exact (neutral h).
      all: apply andb_true_iff in h as [_ h];
        exact (reducts_sound wfΣ hInj hNorm hComparison _ _ _ _ _
          (delta_sound Γ t) (delta_sound Γ u) (ok _ _ _ h)).
    + rewrite andb_true_iff. intros [_ h].
      exact (reducts_sound wfΣ hInj hNorm hComparison _ _ _ _ _
        (delta_sound Γ t) (delta_sound Γ u) (ok _ _ _ h)).
Qed.

Lemma deq_sound c n Γ t u :
    deq declarations universes prefer c n Γ t u = true ->
    comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  induction n as [|n IH] in Γ, t, u |- *; cbn [deq]; unfold remember;
    rewrite !orb_true_iff; intros [[same|irr]|rest];
    try (destruct direct in same;
      [exact (shortcut_sound wfΣ hInj hHeads hNorm hComparison _ _ _ same)
      |exact (same_sound Γ t u same)]);
    try exact (proof_argument_sound wfΣ hInj hNorm hComparison translated _ _ _ irr);
    try discriminate.
  apply (reducts_sound wfΣ hInj hNorm hComparison _ _ _ _ _ (core_sound Γ t) (core_sound Γ u)).
  destruct rest as [[[fast|sorts]|slow]|again].
  - unfold quick in fast. rewrite !orb_true_iff in fast.
    destruct fast as [[same|lam]|prod].
    + exact (same_sound _ _ _ same).
    + exact (lambda_with_sound wfΣ hInj hHeads hNorm hComparison _ IH _ _ _ lam).
    + exact (product_with_sound wfΣ hInj hNorm hComparison _ IH _ _ _ prod).
  - apply andb_true_iff in sorts as [_ sorts]. exact (compare_sorts_sound _ IH _ _ _ sorts).
  - exact (lazy_delta_sound _ IH _ _ _ slow).
  - apply andb_true_iff in again as [_ again]. exact (retry_sound _ IH _ _ _ again).
Qed.

End Ordering.

Lemma try_conversion_sound Γ t u :
    try_conversion declarations universes Γ t u = true ->
    comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  unfold try_conversion. destruct (attempt _ _ _) as [answer completed].
  intro ok. exact (deq_sound (ordering declarations) tt 96 Γ t u (completed ok)).
Qed.
End Soundness.
End FastConversion.

From MetaRocq.PCUIC Require Import PCUICConversionChain PCUICAlphaAdmissible PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICChainCollapse PCUICArityRaise PCUICNormalSound PCUICFixArgumentRelevance.
From MetaRocq.PCUIC.Conversion Require PCUICErasureNormalDeterminism.
From MetaRocq.SafeChecker Require Import TemplateConversionCumul TemplateConversionCumulSound
  TemplateConversionFoundations PCUICSafeConversionElChains.
From MetaRocq.Utils Require Import MRSquash MRProd.

(** Cumulative comparison of sorted types. Only equality subrequests use
    the equality table. Cumulativity is directional and has at most one
    cumulative child, either the codomain or a pair of exposed heads. *)
Module FastCumul.
Import TemplateConversionTranslation.
Import FastConversion.
Section Algorithm.
Context (ds : Ast.Env.global_declarations) (us : template_universe_comparison).

Definition advance Γ t u :=
  match plan (priority ds t) (priority ds u) with
  | finish => (t,u)
  | left_only => (delta ds us Γ t,u)
  | right_only => (t,delta ds us Γ u)
  | both => (delta ds us Γ t,delta ds us Γ u)
  end.

Fixpoint leq (c : cache) (fuel : nat) (probe : bool) Γ t u :=
  eqb_template_term t u ||
  match fuel with
  | 0 => false
  | S n =>
    let x := whnf_core ds us Γ t in let y := whnf_core ds us Γ u in
    let equal := deq ds us (ordering ds) c 96 Γ in
    match template_cumul_heads x y with
    | cumul_heads_sorts b a =>
        match template_sort_leq us b a with Some true => true | _ => false end
    | cumul_heads_prods na D B na' D' A =>
        ReflectEq.eqb (binder_relevance na) (binder_relevance na') &&
        equal D D' && leq c n true (Ast.Env.vass na' D' :: Γ) B A
    | cumul_heads_other =>
        (* Equality already follows the delta spine. On a decline, expose
           hidden arities without repeating that search at every link. *)
        (probe && equal t u) ||
        let '(l,r) := advance Γ x y in
        negb (eqb_template_term l x && eqb_template_term r y) &&
        leq c n false Γ l r
    end
  end.

Definition try_cumul Γ t u :=
  proj1_sig (attempt ds us (fun c => leq c 96 true Γ t u)).
End Algorithm.

Section Soundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst Σ)) = Some declarations).
Local Abbreviation universes := (template_universes Σ).

Local Lemma view Γ B sB w :
  Σ ⨾ Γ ⊢ B : tSort sB ->
  whnf_sound (Σ := Σ) (trans_local Γ) (trans B) (Some w) ->
  ∥ ∑ H s, (trans H = w) × Σ ⨾ Γ ⊢ H : tSort s × Chain Σ Γ B H × (strip_up H = H)
    × arity_unlifted H ∥.
Proof.
  intros typed ok.
  pose proof (type_Sort Σ Γ sB (typing_wf_local typed)
    (PCUICWfUniverses.typing_wf_sort wfΣ typed)) as sorted.
  assert (rel : Sort.is_sprop (Sort.super sB) = false) by (destruct sB; reflexivity).
  destruct (ok Γ B _ _ eq_refl eq_refl typed sorted rel w eq_refl) as [[H [e st]]].
  pose proof (snd (conv_typing wfΣ _ _ _ _ st)) as hH.
  destruct (strip_up_chain hH) as [s' [hS ch]].
  assert (idem : strip_up (strip_up H) = strip_up H) by (clear; induction H; cbn; auto).
  constructor. exists (strip_up H), s'.
  split; [|split; [|split; [|split]]].
  - now rewrite trans_strip_up.
  - exact hS.
  - exact (chain_cons (sB; st) ch).
  - exact idem.
  - unfold arity_unlifted. rewrite idem.
    destruct (strip_up H) eqn:shape; try exact Logic.I.
    exact (PCUICErasureNormalDeterminism.upA_not_type wfΣ hNorm hInj hS).
Qed.

Local Lemma equality Γ B A sB sA :
  Σ ⨾ Γ ⊢ B : tSort sB -> Σ ⨾ Γ ⊢ A : tSort sA ->
  comparison_sound (Σ := Σ) (trans_local Γ) (trans B) (trans A) (Some true) ->
  ∥ Chain Σ Γ B A ∥.
Proof.
  intros hB hA ok. exact (ok eq_refl Γ B A eq_refl eq_refl eq_refl
    (tSort sB) (tSort sA) hB hA (inl (inr (sB; (sA; (eq_refl, eq_refl)))))).
Qed.

Local Lemma advance_sound Γ t u :
  let '(l,r) := advance declarations universes Γ t u in
  whnf_sound (Σ := Σ) Γ t (Some l) /\ whnf_sound (Σ := Σ) Γ u (Some r).
Proof.
  unfold advance. destruct (plan _ _); split;
    first [exact (unchanged_sound _ _) | exact (delta_sound wfΣ hInj hHeads hNorm translated _ _)].
Qed.

Lemma leq_sound c n probe Γ B A sB sA :
  Σ ⨾ Γ ⊢ B : tSort sB -> Σ ⨾ Γ ⊢ A : tSort sA ->
  leq declarations universes c n probe (trans_local Γ) (trans B) (trans A) = true ->
  ∥ Raise Σ Γ B A ∥.
Proof.
  induction n as [|n IH] in probe, Γ, B, A, sB, sA |- *; intros hB hA ok;
    cbn [leq] in ok; apply orb_true_iff in ok as [same|ok];
    try (destruct (equality _ _ _ _ _ hB hA
      (same_sound wfΣ hInj hHeads hNorm hComparison _ _ _ same)) as [chain];
      exact (sq (raise_chain _ _ _ _ chain))); [discriminate|].
  pose proof (core_sound wfΣ hInj hHeads hNorm hComparison translated (trans_local Γ) (trans B)) as lb.
  pose proof (core_sound wfΣ hInj hHeads hNorm hComparison translated (trans_local Γ) (trans A)) as ra.
  remember (whnf_core _ _ _ (trans B)) as x in *.
  remember (whnf_core _ _ _ (trans A)) as y in *.
  destruct (view _ _ _ _ hB lb) as [(HB & s & tB & hHB & chB & sHB & pB)].
  destruct (view _ _ _ _ hA ra) as [(HA & r & tA & hHA & chA & sHA & pA)].
  destruct (cumul_heads_cases x y)
    as [[(b & a & -> & ->) | (na & D & B' & na' & D' & A' & -> & ->)] | other].
  - cbn [template_cumul_heads] in ok.
    destruct (template_sort_leq universes b a) as [[|]|] eqn:le; try discriminate.
    pose proof (trans_strip_up_sort _ _ pB tB) as eB. rewrite sHB in eB. subst HB.
    pose proof (trans_strip_up_sort _ _ pA tA) as eA. rewrite sHA in eA. subst HA.
    exact (sq (raise_sort _ _ _ _ b a chB (chain_sym chA)
      (typing_sort_wf wfΣ hHA) (template_sort_leq_sound _ _ _ le))).
  - cbn [template_cumul_heads] in ok.
    apply andb_true_iff in ok as [dom body]. apply andb_true_iff in dom as [_ dom].
    destruct (trans_strip_up_prod _ _ _ _ pB tB) as (sD & sX & D0 & X0 & eB & <- & <-).
    rewrite sHB in eB. subst HB.
    destruct (trans_strip_up_prod _ _ _ _ pA tA) as (sD' & sY & D0' & Y0 & eA & <- & <-).
    rewrite sHA in eA. subst HA.
    destruct (inversion_tProd hHB) as [hD0 hX0].
    destruct (inversion_tProd hHA) as [hD0' hY0].
    destruct (equality _ _ _ _ _ (conv_boundary_vass_typ hD0) (conv_boundary_vass_typ hD0')
      (deq_sound wfΣ hInj hHeads hNorm hComparison translated _ _ _ _ _ _ dom)) as [cd].
    pose proof (normal_ctx_transport_vass_chain (na := na') (na' := na) (s' := sD) wfΣ
      (typing_wf_local hY0) (chain_sym cd)) as tr.
    pose proof (tr.2.1 [] _ _ hX0) as hX0'. cbn in hX0'.
    destruct (IH true _ _ _ _ _ hX0' hY0 body) as [raised].
    exact (sq (raise_prod _ _ _ _ na sD sX D0 X0 na' sD' sY D0' Y0
      chB (chain_sym cd) (chain_sym chA) raised)).
  - rewrite other in ok. apply orb_true_iff in ok as [equal|next].
    + apply andb_true_iff in equal as [_ equal].
      destruct (equality _ _ _ _ _ hB hA
        (deq_sound wfΣ hInj hHeads hNorm hComparison translated _ _ _ _ _ _ equal)) as [chain].
      exact (sq (raise_chain _ _ _ _ chain)).
    + pose proof (advance_sound (trans_local Γ) x y) as moved.
      destruct (advance _ _ _ x y) as [l r'] eqn:step in next, moved.
      destruct moved as [ml mr]. apply andb_true_iff in next as [_ next].
      rewrite <- tB in ml. rewrite <- tA in mr.
      destruct (view _ _ _ _ hHB ml) as [(L & sL & eL & hL & cL & _)].
      destruct (view _ _ _ _ hHA mr) as [(R & sR & eR & hR & cR & _)].
      rewrite <- eL, <- eR in next.
      destruct (IH false _ _ _ _ _ hL hR next) as [raised].
      exact (sq (raise_chain_left _ (chain_trans chB cL)
        (raise_chain_right _ raised (chain_sym (chain_trans chA cR))))).
Qed.

Theorem try_cumul_sound Γ B A sB sA :
  Σ ⨾ Γ ⊢ B : tSort sB -> Σ ⨾ Γ ⊢ A : tSort sA ->
  try_cumul declarations universes (trans_local Γ) (trans B) (trans A) = true ->
  ∥ Raise Σ Γ B A ∥.
Proof.
  unfold try_cumul. destruct (attempt _ _ _) as [answer completed].
  intros hB hA ok. exact (leq_sound tt 96 true _ _ _ _ _ hB hA (completed ok)).
Qed.
End Soundness.
End FastCumul.
