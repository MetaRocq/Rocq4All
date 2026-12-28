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

(** * Memo-parametric soundness

    The comparison below is defined for an arbitrary record of memo
    primitives [primitives]. A primitive never returns a bare positive
    answer: it either returns the result of the computation it was given,
    or a stored entry, and every entry carries a proof of conversion (or of
    head reduction) valid in every environment translated to [ds] with
    universe comparison [us]. A stored entry is used only after a proved
    Rocq comparison of its key with the request. The soundness theorems
    in [Memo] hold for every value of [primitives]; [native] is the Rocq
    reference instance whose three functions extraction replaces by the
    native tables of [Ln_argument_memo.Fast]. *)
Definition proved_conversion (ds : Ast.Env.global_declarations)
    (us : template_universe_comparison) Γ t u : Prop :=
  forall (cf : checker_flags) (gc : GuardChecker) (pc : PositivityCriterion)
    (pst : PositivityStable) (gcc : PCUICGuardSpecification.GuardCheckerCorrect)
    (Σ : global_env_ext), wf Σ ->
    DeepTypeCtorInjStatement Σ -> DeclarativeNeutralInjectivity Σ ->
    TypingCertificates.DeepNormalizationIn Σ -> DeclarativeComparisonInjectivity Σ ->
    trans_global_decls (PCUICEnvironment.declarations (fst Σ)) = Some ds ->
    us = template_universes Σ ->
    comparison_sound (Σ := Σ) Γ t u (Some true).

Definition proved_whnf (ds : Ast.Env.global_declarations)
    (us : template_universe_comparison) Γ t w : Prop :=
  forall (cf : checker_flags) (gc : GuardChecker) (pc : PositivityCriterion)
    (pst : PositivityStable) (gcc : PCUICGuardSpecification.GuardCheckerCorrect)
    (Σ : global_env_ext), wf Σ ->
    DeepTypeCtorInjStatement Σ -> DeclarativeNeutralInjectivity Σ ->
    TypingCertificates.DeepNormalizationIn Σ -> DeclarativeComparisonInjectivity Σ ->
    trans_global_decls (PCUICEnvironment.declarations (fst Σ)) = Some ds ->
    us = template_universes Σ ->
    whnf_sound (Σ := Σ) Γ t (Some w).

Definition key := (Ast.Env.context * Ast.term * Ast.term)%type.
Definition scope := (Ast.Env.global_declarations * template_universe_comparison)%type.
(** A positive comparison [(Γ,t,u)] in scope [(ds,us)] and its proof.
    Entries do not depend on the scope of the request: the scope is part
    of the key and is compared like the rest of it. *)
Definition entry :=
  { k : scope * key | proved_conversion (fst (fst k)) (snd (fst k))
      (fst (fst (snd k))) (snd (fst (snd k))) (snd (snd k)) }.
(** A head reduct [(Γ,t,w)] in scope [(ds,us)] and its proof. *)
Definition head_entry :=
  { k : scope * key | proved_whnf (fst (fst k)) (snd (fst k))
      (fst (fst (snd k))) (snd (fst (snd k))) (snd (snd k)) }.
Definition answer ds us Γ t u := { b : bool | b = true -> proved_conversion ds us Γ t u }.
Definition reduct ds us Γ t := { w : Ast.term | proved_whnf ds us Γ t w }.

Definition cache : Type := unit.

(** [memo] returns [inl] of the result of [run] or a stored outcome:
    [inr None] declines and [inr (Some e)] proposes [e], which is checked
    against the request. [certify] turns a result into its entry.
    [head] is the same for head reducts. [attempt] returns its default or
    the result of [run]; it is polymorphic in the predicate. *)
Record primitives := {
  memo : forall ds us, cache -> nat -> forall Γ t u,
    (answer ds us Γ t u -> option entry) ->
    (unit -> answer ds us Γ t u) -> answer ds us Γ t u + option entry;
  head : forall ds us, bool -> forall Γ t,
    (reduct ds us Γ t -> head_entry) ->
    (unit -> reduct ds us Γ t) -> reduct ds us Γ t + head_entry;
  (** Scope comparisons: [Some] carries a proof, [None] declines. *)
  same_declarations : forall ds ds' : Ast.Env.global_declarations, option (ds = ds');
  same_universes : forall us us' : template_universe_comparison, option (us = us');
  attempt : forall (ds : Ast.Env.global_declarations) (us : template_universe_comparison)
    (P : bool -> Prop), { b | P b } -> (cache -> { b | P b }) -> { b | P b } }.

(** Reference instance. Extraction replaces these three functions. *)
Definition native_memo ds us (_ : cache) (_ : nat) Γ t u
    (_ : answer ds us Γ t u -> option entry)
    (run : unit -> answer ds us Γ t u) : answer ds us Γ t u + option entry :=
  inl (run tt).
Definition native_head ds us (_ : bool) Γ t (_ : reduct ds us Γ t -> head_entry)
    (run : unit -> reduct ds us Γ t) : reduct ds us Γ t + head_entry :=
  inl (run tt).
Definition native_attempt (ds : Ast.Env.global_declarations) (us : template_universe_comparison)
    (P : bool -> Prop) (_ : { b | P b }) (run : cache -> { b | P b }) : { b | P b } :=
  run tt.
Definition native_same_declarations (ds ds' : Ast.Env.global_declarations) : option (ds = ds') :=
  None.
Definition native_same_universes (us us' : template_universe_comparison) : option (us = us') :=
  None.
Definition native : primitives :=
  {| memo := native_memo; head := native_head;
     same_declarations := native_same_declarations; same_universes := native_same_universes;
     attempt := native_attempt |}.

(** Key comparison. [context_physical_shortcut] is extracted to physical
    equality, like [template_physical_shortcut]. *)
Definition context_physical_shortcut (Γ Δ : Ast.Env.context) (reference : unit -> bool) :=
  reference tt.

Definition same_decl (d e : Ast.Env.context_decl) :=
  ReflectEq.eqb (TemplateBasicAst.decl_name d) (TemplateBasicAst.decl_name e) &&
  match TemplateBasicAst.decl_body d, TemplateBasicAst.decl_body e with
  | Some b, Some b' => eqb_template_term b b'
  | None, None => true
  | _, _ => false
  end && eqb_template_term (TemplateBasicAst.decl_type d) (TemplateBasicAst.decl_type e).

Fixpoint same_context (Γ Δ : Ast.Env.context) : bool :=
  context_physical_shortcut Γ Δ (fun _ =>
  match Γ, Δ with
  | [], [] => true
  | d :: Γ', e :: Δ' => same_decl d e && same_context Γ' Δ'
  | _, _ => false
  end).

Lemma eqb_template_term_eq x y : eqb_template_term x y = true -> x = y.
Proof. destruct (eqb_template_term_spec x y); [auto|discriminate]. Qed.

Lemma same_context_eq Γ Δ : same_context Γ Δ = true -> Γ = Δ.
Proof.
  induction Γ as [|[na b A] Γ IH] in Δ |- *; destruct Δ as [|[na' b' A'] Δ];
    cbn; try discriminate; auto.
  unfold same_decl; cbn. rewrite !andb_true_iff. intros [[[n bs] ty] rest].
  apply ReflectEq.eqb_eq in n. apply eqb_template_term_eq in ty.
  rewrite (IH _ rest). destruct b, b'; try discriminate;
    try apply eqb_template_term_eq in bs; subst; reflexivity.
Qed.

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

Definition whnf_step Γ t :=
  match t with
  | Ast.tRel _ | Ast.tLetIn _ _ _ _ | Ast.tCast _ _ _
  | Ast.tCase _ _ _ _ | Ast.tProj _ _ | Ast.tApp _ _ =>
      match core Γ t with Some w => w | None => t end
  | _ => t
  end.

Definition delta_step Γ t :=
  match name t with
  | Some k =>
      match unfold_head ds us k 80 Γ t with Some w => w | None => t end
  | None => t
  end.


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

End Algorithm.


(** Reducing a projection before testing congruence can force reduction
    of a large record even when all of its arguments agree. *)
Definition ordering ds :=
  if direct then fun _ _ : Ast.term => false else prefer_projection ds.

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

Lemma whnf_step_sound Γ t :
  whnf_sound (Σ := Σ) Γ t (Some (whnf_step declarations universes Γ t)).
Proof.
  assert (safe : whnf_sound (Σ := Σ) Γ t
    (Some (match core declarations universes Γ t with Some w => w | None => t end))).
  { destruct (core declarations universes Γ t) as [w|] eqn:run.
    - rewrite <- run. exact (core_step_sound Γ t).
    - apply unchanged_sound. }
  destruct t; first [exact safe | apply unchanged_sound].
Qed.

Lemma delta_step_sound Γ t :
  whnf_sound (Σ := Σ) Γ t (Some (delta_step declarations universes Γ t)).
Proof.
  unfold delta_step. destruct (name t) as [k|]; [|apply unchanged_sound].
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

End Soundness.

(** Each step result is proved in every admissible environment. *)
Lemma whnf_step_proved ds us Γ t : proved_whnf ds us Γ t (whnf_step ds us Γ t).
Proof.
  intros cf gc pc pst gcc Σ wfΣ hInj hHeads hNorm hComparison translated ->.
  exact (whnf_step_sound wfΣ hInj hHeads hNorm hComparison translated Γ t).
Qed.

Lemma delta_step_proved ds us Γ t : proved_whnf ds us Γ t (delta_step ds us Γ t).
Proof.
  intros cf gc pc pst gcc Σ wfΣ hInj hHeads hNorm hComparison translated ->.
  exact (delta_step_sound wfΣ hInj hHeads hNorm translated Γ t).
Qed.

Lemma declined_proof {P : Prop} : false = true -> P.
Proof. discriminate. Qed.

(** The algorithm for any memo primitives. *)
Module Memo.
Section Heads.
Context (p : primitives) (ds : Ast.Env.global_declarations) (us : template_universe_comparison).

Definition certify_head Γ t (w : reduct ds us Γ t) : head_entry :=
  exist ((ds, us), (Γ, t, proj1_sig w)) (proj2_sig w).

Definition in_scope (k : scope) :=
  match same_declarations p (fst k) ds, same_universes p (snd k) us with
  | Some _, Some _ => true
  | _, _ => false
  end.

Lemma in_scope_eq k : in_scope k = true -> k = (ds, us).
Proof.
  destruct k as [d v]. unfold in_scope; cbn.
  destruct (same_declarations p d ds) as [ed|]; [|discriminate].
  destruct (same_universes p v us) as [ev|]; [|discriminate].
  subst. reflexivity.
Qed.

Definition head_hit Γ t (e : head_entry) :=
  in_scope (fst (proj1_sig e)) &&
  same_context (fst (fst (snd (proj1_sig e)))) Γ &&
  eqb_template_term (snd (fst (snd (proj1_sig e)))) t.

Lemma head_hit_sound Γ t e :
  head_hit Γ t e = true -> proved_whnf ds us Γ t (snd (snd (proj1_sig e))).
Proof.
  destruct e as [[sc [[Δ x] w]] ok]. unfold head_hit; cbn in *. rewrite !andb_true_iff.
  intros [[scoped same] eq]. apply in_scope_eq in scoped.
  apply same_context_eq in same. apply eqb_template_term_eq in eq.
  subst. exact ok.
Qed.

(** A proposed entry is used only if its key is the request. *)
Definition remember_head unfold_first Γ t (run : unit -> reduct ds us Γ t) : reduct ds us Γ t :=
  match head p ds us unfold_first Γ t (certify_head Γ t) run with
  | inl w => w
  | inr e =>
      match head_hit Γ t e as b return head_hit Γ t e = b -> reduct ds us Γ t with
      | true => fun hit => exist (snd (snd (proj1_sig e))) (head_hit_sound Γ t e hit)
      | false => fun _ => run tt
      end eq_refl
  end.

Definition whnf_core Γ t :=
  proj1_sig (remember_head false Γ t (fun _ =>
    exist (whnf_step ds us Γ t) (whnf_step_proved ds us Γ t))).

Definition delta Γ t :=
  proj1_sig (remember_head true Γ t (fun _ =>
    exist (delta_step ds us Γ t) (delta_step_proved ds us Γ t))).

Variable projection_first : Ast.term -> Ast.term -> bool.

Definition lazy_delta (cmp : Ast.Env.context -> Ast.term -> Ast.term -> bool) Γ t u :=
  let advance x y :=
    negb (eqb_template_term x t && eqb_template_term y u) && cmp Γ x y in
  let l := priority ds t in
  match plan l (priority ds u) with
  | finish => neutral_with ds us cmp Γ t u || eta ds us cmp Γ t u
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

(** One comparison layer. [cmp] compares at the remaining depth. *)
Definition layer (fuel : nat) (cmp : Ast.Env.context -> Ast.term -> Ast.term -> bool) Γ t u :=
  (if direct then template_partial_shortcut t u else eqb_template_term t u) ||
  proof_argument ds Γ t ||
  match fuel with
  | 0 => false
  | S _ =>
      let x := whnf_core Γ t in let y := whnf_core Γ u in
      quick ds us cmp Γ x y || (direct && compare_sorts ds us cmp Γ x y) ||
      lazy_delta cmp Γ x y || (direct && retry ds us cmp Γ x y)
  end.
End Heads.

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
Context (p : primitives).

Lemma whnf_core_sound Γ t :
  whnf_sound (Σ := Σ) Γ t (Some (whnf_core p declarations universes Γ t)).
Proof.
  unfold whnf_core. destruct (remember_head _ _ _ _ _ _) as [w ok].
  exact (ok _ _ _ _ _ Σ wfΣ hInj hHeads hNorm hComparison translated eq_refl).
Qed.

Lemma delta_sound Γ t :
  whnf_sound (Σ := Σ) Γ t (Some (delta p declarations universes Γ t)).
Proof.
  unfold delta. destruct (remember_head _ _ _ _ _ _) as [w ok].
  exact (ok _ _ _ _ _ Σ wfΣ hInj hHeads hNorm hComparison translated eq_refl).
Qed.

Section Ordering.
Variable prefer : Ast.term -> Ast.term -> bool.

Lemma lazy_delta_sound cmp
    (ok : forall Γ t u, cmp Γ t u = true -> comparison_sound (Σ := Σ) Γ t u (Some true))
    Γ t u :
    lazy_delta p declarations universes prefer cmp Γ t u = true ->
    comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  pose proof (neutral_with_sound wfΣ hInj hHeads hNorm hComparison translated cmp ok Γ t u) as neutral.
  unfold lazy_delta. destruct (plan _ _).
  - rewrite orb_true_iff. intros [h|h];
      [exact (neutral h)|exact (eta_sound wfΣ hInj hHeads hNorm hComparison translated cmp ok Γ t u h)].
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

Lemma layer_sound fuel cmp
    (ok : forall Γ t u, cmp Γ t u = true -> comparison_sound (Σ := Σ) Γ t u (Some true))
    Γ t u :
    layer p declarations universes prefer fuel cmp Γ t u = true ->
    comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  unfold layer. rewrite !orb_true_iff; intros [[same|irr]|rest].
  - destruct direct in same.
    + exact (shortcut_sound wfΣ hInj hHeads hNorm hComparison _ _ _ same).
    + exact (same_sound wfΣ hInj hHeads hNorm hComparison Γ t u same).
  - exact (proof_argument_sound wfΣ hInj hNorm hComparison translated _ _ _ irr).
  - destruct fuel as [|n]; [discriminate|].
    apply (reducts_sound wfΣ hInj hNorm hComparison _ _ _ _ _ (whnf_core_sound Γ t) (whnf_core_sound Γ u)).
    rewrite !orb_true_iff in rest. destruct rest as [[[fast|sorts]|slow]|again].
    + unfold quick in fast. rewrite !orb_true_iff in fast.
      destruct fast as [[same|lam]|prod].
      * exact (same_sound wfΣ hInj hHeads hNorm hComparison _ _ _ same).
      * exact (lambda_with_sound wfΣ hInj hHeads hNorm hComparison _ ok _ _ _ lam).
      * exact (product_with_sound wfΣ hInj hNorm hComparison _ ok _ _ _ prod).
    + apply andb_true_iff in sorts as [_ sorts].
      exact (compare_sorts_sound wfΣ hInj hHeads hNorm hComparison translated _ ok _ _ _ sorts).
    + exact (lazy_delta_sound _ ok _ _ _ slow).
    + apply andb_true_iff in again as [_ again].
      exact (retry_sound wfΣ hInj hHeads hNorm hComparison translated _ ok _ _ _ again).
Qed.
End Ordering.
End Soundness.

Lemma layer_proved p ds us prefer fuel cmp
    (ok : forall Γ t u, cmp Γ t u = true -> proved_conversion ds us Γ t u) Γ t u :
    layer p ds us prefer fuel cmp Γ t u = true -> proved_conversion ds us Γ t u.
Proof.
  intros h cf gc pc pst gcc Σ wfΣ hInj hHeads hNorm hComparison translated ->.
  refine (layer_sound wfΣ hInj hHeads hNorm hComparison translated p prefer fuel cmp _ Γ t u h).
  intros Δ x y hit. exact (ok Δ x y hit _ _ _ _ _ Σ wfΣ hInj hHeads hNorm hComparison translated eq_refl).
Qed.

Section Comparison.
Context (p : primitives) (ds : Ast.Env.global_declarations) (us : template_universe_comparison).
Variable projection_first : Ast.term -> Ast.term -> bool.

Definition certify Γ t u (a : answer ds us Γ t u) : option entry :=
  match a with
  | exist b ok =>
      (if b as b' return (b' = true -> proved_conversion ds us Γ t u) -> option entry
       then fun ok => Some (exist ((ds, us), (Γ, t, u)) (ok eq_refl)) else fun _ => None) ok
  end.

Definition declined Γ t u : answer ds us Γ t u := exist false declined_proof.

Definition hit Γ t u (e : entry) :=
  in_scope p ds us (fst (proj1_sig e)) &&
  same_context (fst (fst (snd (proj1_sig e)))) Γ &&
  eqb_template_term (snd (fst (snd (proj1_sig e)))) t &&
  eqb_template_term (snd (snd (proj1_sig e))) u.

Lemma hit_sound Γ t u e : hit Γ t u e = true -> proved_conversion ds us Γ t u.
Proof.
  destruct e as [[sc [[Δ x] y]] ok]. unfold hit; cbn in *. rewrite !andb_true_iff.
  intros [[[scoped same] ex] ey]. apply in_scope_eq in scoped.
  apply same_context_eq in same.
  apply eqb_template_term_eq in ex. apply eqb_template_term_eq in ey. subst. exact ok.
Qed.

(** A proposed entry is used only if its key is the request. *)
Definition remember c fuel Γ t u (run : unit -> answer ds us Γ t u) : answer ds us Γ t u :=
  match memo p ds us c fuel Γ t u (certify Γ t u) run with
  | inl a => a
  | inr None => declined Γ t u
  | inr (Some e) =>
      match hit Γ t u e as b return hit Γ t u e = b -> answer ds us Γ t u with
      | true => fun h => exist true (fun _ => hit_sound Γ t u e h)
      | false => fun _ => run tt
      end eq_refl
  end.

Fixpoint deq_checked (c : cache) (fuel : nat) Γ t u {struct fuel} : answer ds us Γ t u :=
  remember c fuel Γ t u (fun _ =>
    let next := match fuel return
        { cmp | forall Δ x y, cmp Δ x y = true -> proved_conversion ds us Δ x y } with
      | 0 => exist (P := fun cmp => forall Δ x y, cmp Δ x y = true -> proved_conversion ds us Δ x y)
                 (fun _ _ _ => false) (fun _ _ _ => declined_proof)
      | S n => exist (P := fun cmp => forall Δ x y, cmp Δ x y = true -> proved_conversion ds us Δ x y)
                 (fun Δ x y => proj1_sig (deq_checked c n Δ x y))
                 (fun Δ x y => proj2_sig (deq_checked c n Δ x y))
      end in
    exist (layer p ds us projection_first fuel (proj1_sig next) Γ t u)
      (layer_proved p ds us projection_first fuel _ (proj2_sig next) Γ t u)).

Definition deq c fuel Γ t u := proj1_sig (deq_checked c fuel Γ t u).
End Comparison.

(** All clients use the same projection ordering. *)
Definition try_conversion p ds us Γ t u :=
  let P := fun b : bool => b = true -> exists c, deq p ds us (ordering ds) c 96 Γ t u = true in
  proj1_sig (attempt p ds us P
    (exist (P := P) false declined_proof)
    (fun c => exist (P := P) (deq p ds us (ordering ds) c 96 Γ t u) (fun h => ex_intro _ c h))).

Section Correct.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst Σ)) = Some declarations).
Local Abbreviation universes := (template_universes Σ).
Context (p : primitives).

Lemma deq_sound prefer c n Γ t u :
    deq p declarations universes prefer c n Γ t u = true ->
    comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  unfold deq. destruct (deq_checked _ _ _ _ _ _ _ _ _) as [b ok]; cbn. intro h.
  exact (ok h _ _ _ _ _ Σ wfΣ hInj hHeads hNorm hComparison translated eq_refl).
Qed.

Theorem try_conversion_sound Γ t u :
    try_conversion p declarations universes Γ t u = true ->
    comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  unfold try_conversion; cbv zeta. destruct (attempt _ _ _ _ _ _) as [b ok]; cbn [proj1_sig].
  intros h. destruct (ok h) as [c run]. exact (deq_sound _ c 96 Γ t u run).
Qed.
End Correct.
End Memo.

(** The reference instance. Extraction replaces only [native_memo],
    [native_head] and [native_attempt]; the theorems of [Memo] cover any
    replacement which is a value of type [primitives]. *)
Definition whnf_core ds us := Memo.whnf_core native ds us.
Definition delta ds us := Memo.delta native ds us.
Definition lazy_delta ds us := Memo.lazy_delta native ds us.
Definition deq ds us := Memo.deq native ds us.
Definition try_conversion ds us := Memo.try_conversion native ds us.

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

Lemma core_sound Γ t :
  whnf_sound (Σ := Σ) Γ t (Some (whnf_core declarations universes Γ t)).
Proof. exact (Memo.whnf_core_sound wfΣ hInj hHeads hNorm hComparison translated native Γ t). Qed.

Lemma delta_sound Γ t :
  whnf_sound (Σ := Σ) Γ t (Some (delta declarations universes Γ t)).
Proof. exact (Memo.delta_sound wfΣ hInj hHeads hNorm hComparison translated native Γ t). Qed.

Section Ordering.
Variable prefer : Ast.term -> Ast.term -> bool.

Lemma lazy_delta_sound cmp
    (ok : forall Γ t u, cmp Γ t u = true -> comparison_sound (Σ := Σ) Γ t u (Some true))
    Γ t u :
    lazy_delta declarations universes prefer cmp Γ t u = true ->
    comparison_sound (Σ := Σ) Γ t u (Some true).
Proof. exact (Memo.lazy_delta_sound wfΣ hInj hHeads hNorm hComparison translated native prefer cmp ok Γ t u). Qed.

Lemma deq_sound c n Γ t u :
    deq declarations universes prefer c n Γ t u = true ->
    comparison_sound (Σ := Σ) Γ t u (Some true).
Proof. exact (Memo.deq_sound wfΣ hInj hHeads hNorm hComparison translated native prefer c n Γ t u). Qed.

End Ordering.

Lemma try_conversion_sound Γ t u :
    try_conversion declarations universes Γ t u = true ->
    comparison_sound (Σ := Σ) Γ t u (Some true).
Proof. exact (Memo.try_conversion_sound wfΣ hInj hHeads hNorm hComparison translated native Γ t u). Qed.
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
(** Cumulativity for any memo primitives. *)
Module CumulMemo.
Section Algorithm.
Context (p : primitives) (ds : Ast.Env.global_declarations) (us : template_universe_comparison).

Definition advance Γ t u :=
  match plan (priority ds t) (priority ds u) with
  | finish => (t,u)
  | left_only => (Memo.delta p ds us Γ t,u)
  | right_only => (t,Memo.delta p ds us Γ u)
  | both => (Memo.delta p ds us Γ t,Memo.delta p ds us Γ u)
  end.

Fixpoint leq (c : cache) (fuel : nat) (probe : bool) Γ t u :=
  eqb_template_term t u ||
  match fuel with
  | 0 => false
  | S n =>
    let x := Memo.whnf_core p ds us Γ t in let y := Memo.whnf_core p ds us Γ u in
    let equal := Memo.deq p ds us (ordering ds) c 96 Γ in
    match template_cumul_heads x y with
    | cumul_heads_sorts b a =>
        (* Without cumulativity a sort lift is not a raise; decline. *)
        template_use_cumulativity us &&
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
  let P := fun b : bool => b = true -> exists c, leq c 96 true Γ t u = true in
  proj1_sig (attempt p ds us P
    (exist (P := P) false declined_proof)
    (fun c => exist (P := P) (leq c 96 true Γ t u) (fun h => ex_intro _ c h))).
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
Context (p : primitives).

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
  let '(l,r) := advance p declarations universes Γ t u in
  whnf_sound (Σ := Σ) Γ t (Some l) /\ whnf_sound (Σ := Σ) Γ u (Some r).
Proof.
  unfold advance. destruct (plan _ _); split;
    first [exact (unchanged_sound _ _) | exact (Memo.delta_sound wfΣ hInj hHeads hNorm hComparison translated p _ _)].
Qed.

Lemma leq_sound c n probe Γ B A sB sA :
  Σ ⨾ Γ ⊢ B : tSort sB -> Σ ⨾ Γ ⊢ A : tSort sA ->
  leq p declarations universes c n probe (trans_local Γ) (trans B) (trans A) = true ->
  ∥ Raise Σ Γ B A ∥.
Proof.
  induction n as [|n IH] in probe, Γ, B, A, sB, sA |- *; intros hB hA ok;
    cbn [leq] in ok; apply orb_true_iff in ok as [same|ok];
    try (destruct (equality _ _ _ _ _ hB hA
      (same_sound wfΣ hInj hHeads hNorm hComparison _ _ _ same)) as [chain];
      exact (sq (raise_chain _ _ _ _ chain))); [discriminate|].
  pose proof (Memo.whnf_core_sound wfΣ hInj hHeads hNorm hComparison translated p (trans_local Γ) (trans B)) as lb.
  pose proof (Memo.whnf_core_sound wfΣ hInj hHeads hNorm hComparison translated p (trans_local Γ) (trans A)) as ra.
  remember (Memo.whnf_core _ _ _ _ (trans B)) as x in *.
  remember (Memo.whnf_core _ _ _ _ (trans A)) as y in *.
  destruct (view _ _ _ _ hB lb) as [(HB & s & tB & hHB & chB & sHB & pB)].
  destruct (view _ _ _ _ hA ra) as [(HA & r & tA & hHA & chA & sHA & pA)].
  destruct (cumul_heads_cases x y)
    as [[(b & a & -> & ->) | (na & D & B' & na' & D' & A' & -> & ->)] | other].
  - cbn [template_cumul_heads] in ok.
    apply andb_true_iff in ok as [cumulative ok].
    change (template_use_cumulativity universes) with use_cumulativity in cumulative.
    destruct (template_sort_leq universes b a) as [[|]|] eqn:le; try discriminate.
    pose proof (trans_strip_up_sort _ _ pB tB) as eB. rewrite sHB in eB. subst HB.
    pose proof (trans_strip_up_sort _ _ pA tA) as eA. rewrite sHA in eA. subst HA.
    exact (sq (raise_sort _ _ _ _ b a cumulative chB (chain_sym chA)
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
      (Memo.deq_sound wfΣ hInj hHeads hNorm hComparison translated p _ _ _ _ _ _ dom)) as [cd].
    pose proof (normal_ctx_transport_vass_chain (na := na') (na' := na) (s' := sD) wfΣ
      (typing_wf_local hY0) (chain_sym cd)) as tr.
    pose proof (tr.2.1 [] _ _ hX0) as hX0'. cbn in hX0'.
    destruct (IH true _ _ _ _ _ hX0' hY0 body) as [raised].
    exact (sq (raise_prod _ _ _ _ na sD sX D0 X0 na' sD' sY D0' Y0
      chB (chain_sym cd) (chain_sym chA) raised)).
  - rewrite other in ok. apply orb_true_iff in ok as [equal|next].
    + apply andb_true_iff in equal as [_ equal].
      destruct (equality _ _ _ _ _ hB hA
        (Memo.deq_sound wfΣ hInj hHeads hNorm hComparison translated p _ _ _ _ _ _ equal)) as [chain].
      exact (sq (raise_chain _ _ _ _ chain)).
    + pose proof (advance_sound (trans_local Γ) x y) as moved.
      destruct (advance _ _ _ _ x y) as [l r'] eqn:step in next, moved.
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
  try_cumul p declarations universes (trans_local Γ) (trans B) (trans A) = true ->
  ∥ Raise Σ Γ B A ∥.
Proof.
  unfold try_cumul; cbv zeta. destruct (attempt _ _ _ _ _ _) as [b ok]; cbn [proj1_sig].
  intros hB hA h. destruct (ok h) as [c run].
  exact (leq_sound c 96 true _ _ _ _ _ hB hA run).
Qed.
End Soundness.
End CumulMemo.

(** The reference instance; see [FastConversion.native]. *)
Definition leq ds us := CumulMemo.leq native ds us.
Definition try_cumul ds us := CumulMemo.try_cumul native ds us.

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

Theorem try_cumul_sound Γ B A sB sA :
  Σ ⨾ Γ ⊢ B : tSort sB -> Σ ⨾ Γ ⊢ A : tSort sA ->
  try_cumul declarations universes (trans_local Γ) (trans B) (trans A) = true ->
  ∥ Raise Σ Γ B A ∥.
Proof. exact (CumulMemo.try_cumul_sound wfΣ hInj hHeads hNorm hComparison translated native Γ B A sB sA). Qed.
End Soundness.
End FastCumul.
