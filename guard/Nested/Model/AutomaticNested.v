(* Distributed under the terms of the MIT license. *)
(** Automatic certificates for the Nested executable. Dispatch on the
    positions of the majors and recursive occurrences. These are invariant
    under substitution of ambient methods. *)
From Stdlib Require Import ssreflect Bool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
  PCUICGuardObligations PCUICInstDef PCUICSigmaCalculus PCUICBodyWeakeningEnv
  PCUICPositivityDefault PCUICWeakeningEnvTyp PCUICGuardCorrectSpec PCUICFixObligation PCUICCumulativitySpec.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICFixShapeInst PCUICFixShapeSkeleton PCUICFixShapeAlpha
  PCUICGuardCorrectProofs PCUICStructuralGuard PCUICNestedStructural
  PCUICListMethodCorrect TemplateLeanGuard.
From MetaRocq.SetModel Require Import SetTheory ModelSets SetLogic GuardInst PositivityInst
  CertifiedCallbacks Nonrecursive ReplayFallback ReplayCases.
Import FixShape.
Set Default Goal Selector "!".

From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateGuardReadback TemplateGuardSpecification
  TemplateConversionFoundations TemplateDirectCheckEliminations TemplateDirectInductiveCorrectness
  TemplateCheckCompleteness TemplateRecursiveWellformed TemplateStaged TemplateRecovery.
From MetaRocq.SetModel Require Import NestedCertificate.
From MetaRocq.SetModel Require ModelNoInductives.
Import TemplateConversionContexts.

Module AutomaticNested (Import Z : IZFU) (Import C : ChoiceOp Z).
Module B := CallbackModel Z C.
Module D := B.U.Ls.
Module F := ReplayFallbackF Z C D.
Module Base := Nonrecursive.

(** The singleton extensions for successive matches, lists and ambient
    methods all inspect the first argument. Other recursive blocks use
    structural descent or the annotated call and callback verifier. *)
Definition align mf :=
  negb (Base.independent mf) &&
  match map (@rarg sort term) mf with [0] => false | _ => true end.
Definition accepts Σ mf :=
  if align mf then F.fallbackb Σ mf else Base.accepts Σ.1 mf.
Definition obligations Σ mf :=
  if align mf then F.fallback_obs Σ mf else Base.obligations Σ.1 mf.
Definition checker : GuardChecker :=
  {| guard := fun b Σ _ mf =>
       match b with Fix => accepts Σ mf = true | CoFix => False end;
     guard_obligations := obligations;
     guard_depth := fun _ d => MetaRocq.PCUIC.PCUICGuardDepth.def_depth d |}.

Lemma align_skeleton mf :
  align mf = (negb (Base.free (map guard_skeleton_def mf)) &&
    match map (@rarg sort term) (map guard_skeleton_def mf) with [0] => false | _ => true end).
Proof. unfold align, Base.independent. now rw map_map. Qed.

Lemma align_inst mf σ : align (inst_mfix mf σ) = align mf.
Proof. unfold align. rw Base.independent_inst. unfold inst_mfix. now rw map_map. Qed.

Lemma align_su mf u : align (subst_instance_mfix mf u) = align mf.
Proof. unfold align. rw Base.independent_su. unfold subst_instance_mfix. now rw map_map. Qed.

Lemma lookup (Σ Σ' : global_env_ext) mf (keep : inductive_lookup_agree Σ.1 Σ'.1) :
  accepts Σ mf = true -> accepts Σ' mf = true /\ obligations Σ' mf = obligations Σ mf.
Proof.
  unfold accepts, obligations. destruct (align mf).
  - exact (F.fallback_lookup _ _ _ keep).
  - exact (Base.transfer _ _ _ (answers_alike_inductive _ _ keep)).
Qed.

Lemma pending Σ kn md mf (Σ' : global_env_ext) :
  answers_alike (arities_env Σ kn md).1 Σ'.1 lookup_ind ->
  (forall c, (c == kn) = false -> lookup_env Σ'.1 c = lookup_env Σ.1 c) ->
  accepts (arities_env Σ kn md) mf = true ->
  accepts Σ' mf = true /\ obligations Σ' mf = obligations (arities_env Σ kn md) mf.
Proof.
  intros alike other. unfold accepts, obligations. destruct (align mf).
  - exact (F.fallback_pending _ _ _ _ _ alike other).
  - exact (Base.transfer _ _ _ alike).
Qed.

Lemma raise Σ mf mf' (h : raised_mfix mf mf') :
  accepts Σ mf = true -> accepts Σ mf' = true /\ obligations Σ mf' = obligations Σ mf.
Proof.
  have e : align mf' = align mf.
  { rw !align_skeleton !map_guard_skeleton (raised_mfix_skeleton _ _ h). reflexivity. }
  unfold accepts, obligations. rw e. destruct (align mf).
  - exact (F.fallback_raise _ _ _ h).
  - destruct (Base.raised Σ.1 _ _ h) as [a o]. rw a o. auto.
Qed.

Local Existing Instance checker.
Lemma instantiation {cf : checker_flags} {pc : PositivityCriterion} (Σ : global_env_ext)
    (well : wf Σ) mf σ :
  accepts Σ mf = true -> accepts Σ (inst_mfix mf σ) = true /\
  forall Γ, All (on_obligation (typing Σ) Γ) (obligations Σ mf) ->
    obligations Σ (inst_mfix mf σ) = map (inst_ob σ) (obligations Σ mf).
Proof.
  unfold accepts, obligations. rw align_inst. destruct (align mf).
  - exact (F.fallback_inst Σ well mf σ).
  - exact (Base.nested_inst Σ well mf σ).
Qed.

Lemma universe_change Σ mf u decl :
  accepts Σ mf = true -> accepts (Σ.1,decl) (subst_instance_mfix mf u) = true /\
  forall (cf : checker_flags) Γ, All (on_obligation (@typing cf checker Σ) Γ) (obligations Σ mf) ->
    obligations (Σ.1,decl) (subst_instance_mfix mf u) = map (si_ob u) (obligations Σ mf).
Proof.
  unfold accepts, obligations. rw align_su. destruct (align mf).
  - exact (F.fallback_su (gc:=checker) Σ mf u decl).
  - exact (Base.nested_su (gc:=checker) Σ mf u).
Qed.

Theorem correct (cf : checker_flags) : @GuardCheckerCorrect cf checker.
Proof.
  constructor.
  - constructor.
    + intros Σ Γ mf mf' h ok. exact (proj1 (raise _ _ _ h ok)).
    + intros Σ Γ mf mf' i same ok.
      have sk := guard_skeleton_upto_names _ _ _ same.
      change (accepts Σ mf = true) in ok. change (accepts Σ mf' = true).
      unfold accepts in *. rw !align_skeleton -sk. rw align_skeleton in ok.
      destruct (_ && _).
      * exact (@guard_eq_term cf F.fallback (F.fallback_correct cf) Fix Σ Γ mf mf' i same ok).
      * unfold Base.accepts, Base.independent in *. rw -sk.
        apply orb_true_iff in ok as [h|h]; apply orb_true_iff; [now left|right].
        exact (@guard_eq_term cf MethodStructural.checker (MethodStructural.method_structural_correct cf)
          Fix Σ Γ mf mf' i same h).
    + intros Σ Σ' Γ mf [_ keep _ _] ok.
      exact (proj1 (lookup Σ Σ' mf (fun k md => keep k _) ok)).
    + intros Σ kn md Γ mf _ ok.
      exact (proj1 (pending Σ kn md mf Σ (answers_alike_arities _ _ _) (fun _ _ => eq_refl) ok)).
    + intros flags Σ Γ Γ' mf _ ok. exact ok.
    + intros flags Σ Γ mf u decl _ ok. exact (proj1 (universe_change Σ mf u decl ok)).
    + intros flags pc Σ well Γ Δ mf σ _ ok. exact (proj1 (instantiation Σ well mf σ ok)).
    + intros flags pc P Σ well Γ Δ mf f _ ok. rw rename_mfix_inst.
      exact (proj1 (instantiation Σ well mf (ren f) ok)).
  - constructor; intros; contradiction.
  - constructor.
    + intros Σ Σ' Γ mf [keep _] ok _. exact (proj2 (lookup Σ Σ' mf keep ok)).
    + intros Σ kn md Γ mf _ ok.
      exact (proj2 (pending Σ kn md mf Σ (answers_alike_arities _ _ _) (fun _ _ => eq_refl) ok)).
    + intros Σ kn md md' Γ mf ok.
      refine (proj2 (pending Σ kn md mf (arities_env Σ kn md')
        (answers_alike_arities_swap _ _ _ _) _ ok)).
      intros c other. change ((if c == kn then Some (InductiveDecl (arities_decl md'))
                               else lookup_env Σ.1 c) = lookup_env Σ.1 c). now rw other.
    + intros Σ Γ mf u decl ok ty. exact (proj2 (universe_change Σ mf u decl ok) cf Γ ty).
    + intros pc Σ well Γ mf σ ok ty. exact (proj2 (instantiation Σ well mf σ ok) Γ ty).
    + intros pc Σ well Γ mf f ok ty. rw rename_mfix_inst.
      exact (proj2 (instantiation Σ well mf (ren f) ok) Γ ty).
    + intros Σ Γ mf mf' ok raised. exact (proj2 (raise Σ mf mf' raised ok)).
    + intros; reflexivity.
    + intros; reflexivity.
    + intros Σ Γ mf u decl ok. exact (MetaRocq.PCUIC.PCUICGuardDepth.def_depth_si mf u).
    + intros pc Σ well Γ mf σ ok ty. cbn in ok, ty |- *.
      unfold accepts in ok. unfold obligations in ty. destruct (align mf).
      * exact (F.fallback_depth_inst (gc:=checker) Σ mf σ ok Γ ty).
      * exact (Base.depth_inst (gc:=checker) Σ well mf σ ok Γ ty).
    + intros Σ Γ mf f ok. exact (MetaRocq.PCUIC.PCUICGuardDepth.def_depth_rename mf f).
    + intros Σ Γ mf mf' ok raised. exact (MetaRocq.PCUIC.PCUICGuardDepth.def_depth_raise mf mf' raised).
    + intros pc Σ well Γ mf ok _. exact (MetaRocq.PCUIC.PCUICGuardDepth.def_depth_shape mf).
Qed.

Lemma body_stable (cf : checker_flags) : @GuardBodyStable cf checker.
Proof.
  intros b Σ Σ' Γ mf agree _ accepted. destruct b; [|exact accepted].
  exact (proj1 (lookup Σ Σ' mf (ba_inductive _ _ agree) accepted)).
Qed.
Section Certificates.
Context {cf : checker_flags}.
Local Instance laws : GuardCheckerCorrect := correct cf.
Local Existing Instance lean_template_guard.

Definition remaining Σ Γ mf := ReplayCases.remaining Σ Γ mf (obligations Σ mf).

(** Every test is computable. The type checker supplies the signatures
    and bodies. A true result requires no additional branch evidence. *)
Definition check (Σ : global_env_ext) Γ mf :=
  wf_fixpoint Σ mf && accepts Σ mf &&
  match remaining Σ Γ mf with [] => true | _ => false end.

Theorem members Σ Γ mf :
  wf_local Σ Γ ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mf ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mf) Γ) mf ->
  check Σ Γ mf = true ->
  All (fun ob => Σ ⨾ Γ ,,, fix_context mf ,,, ob_ctx ob ⊢ ob_term ob : ob_type ob)
    (domain_obligations Σ mf) ->
  forall i d, nth_error mf i = Some d -> Σ ⨾ Γ ⊢ tFix mf i : d.(dtype).
Proof.
  unfold check. intros local sigs defs [[shape gd]%andb_true_iff residual]%andb_true_iff doms i d sel.
  refine (type_Fix Σ Γ mf i d local gd sel (All_def_type_c_of sigs)
    (All_def_body_c_of defs) shape _ doms).
  refine (ReplayCases.complete Σ Γ mf (obligations Σ mf) local defs _).
  change (All (on_obligation (typing Σ) Γ) (remaining Σ Γ mf)).
  destruct (remaining Σ Γ mf); [constructor|discriminate].
Qed.

Theorem witness Σ ds Γ mf :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mf ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mf) Γ) mf ->
  check Σ Γ mf = true ->
  All (fun ob => Σ ⨾ Γ ,,, fix_context mf ,,, ob_ctx ob ⊢ ob_term ob : ob_type ob)
    (domain_obligations Σ mf) ->
  direct_recursive_witness_at (Σ:=Σ) (NestedCertificate.run Σ ds) Γ false
    (map template_erased_definition mf).
Proof.
  intros sigs defs done doms initial erased local _ _ _.
  constructor. exists mf. split; [symmetry; exact erased|exact (members Σ Γ mf local sigs defs done doms)].
Qed.

Context {pc : PositivityCriterion} {pst : PositivityStable}.

(** Recovery is a statement about one output of bidirectional annotation,
    before a member is selected. The shape test already ran on the source. *)
Definition recover : Prop :=
  forall (Σ : global_env_ext) ds (well : wf Σ) inj norm cmp,
    staged_declarations_translation Σ.1.(declarations) ds ->
    forall Γ raw initial,
    map template_erased_definition initial = raw ->
    wf_local Σ Γ ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) initial ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context initial) Γ) initial ->
    NestedCertificate.run Σ ds false (trans_local Γ) raw = true ->
    ∥ ∑ source, ∑ out, ProofProduct
       (template_guard_view Σ ds source = raw /\ map template_erased_definition out = raw)
       (checked_reannotation (fun Σ _ _ Γ _ out =>
           accepts Σ out = true /\ remaining Σ Γ out = [])
          Σ ds false Γ source out well inj norm cmp) ∥.

(** The pointwise version needs the annotation trace only for this
    particular call. A different annotation on the original input is fine. *)
Theorem from_annotation (Σ : global_env_ext) ds Γ source out (well : wf Σ) inj norm cmp
    (tr : staged_declarations_translation Σ.1.(declarations) ds)
    (trace : checked_reannotation (fun Σ _ _ Γ _ out =>
        accepts Σ out = true /\ remaining Σ Γ out = [])
      Σ ds false Γ source out well inj norm cmp)
    (same : template_guard_view Σ ds source = map template_erased_definition out) :
    direct_recursive_witness_at (Σ:=Σ) (NestedCertificate.run Σ ds) Γ false
      (template_guard_view Σ ds source).
Proof.
  intros initial erased local types bodies accepted.
  destruct trace as [[[[gd empty] derivation] sigs] defs].
  apply andb_true_iff in accepted as [_ formed]. rw same in formed.
  pose proof (direct_wf_fixpoint_sound well inj norm tr sigs defs formed) as shape.
  constructor. exists out. split; [now rw erased|].
  apply (members Σ Γ out local sigs defs).
  - unfold check. change (wf_fixpoint Σ out = true) in shape. now rw shape gd empty.
  - refine (PCUICFixDomainTyping.domain_obligations_typed well norm inj Γ out gd _ defs).
    refine (ReplayCases.complete Σ Γ out (obligations Σ out) local defs _).
    change (All (on_obligation (typing Σ) Γ) (remaining Σ Γ out)). rw empty. constructor.
Qed.

Theorem blocks (complete : recover) (assumptions : direct_kernel_assumptions) :
    direct_kernel_blocks.
Proof.
  intros Σ ds well tr Γ co raw initial erased local types bodies accepted.
  destruct co; [discriminate|].
  destruct (kernel_injectivity assumptions Σ well) as [inj].
  destruct (kernel_normalization assumptions Σ well) as [norm].
  destruct (kernel_comparison assumptions Σ well) as [cmp].
  destruct (complete Σ ds well inj norm cmp tr Γ raw initial erased local types bodies accepted)
    as [[source [out [[view same] trace]]]].
  subst raw. rw -view in accepted.
  exact (from_annotation Σ ds Γ source out well inj norm cmp tr trace
    (eq_trans view (eq_sym same)) initial (eq_sym view) local types bodies accepted).
Qed.
End Certificates.

Local Instance all_laws (cf : checker_flags) : @GuardCheckerCorrect cf checker := correct cf.
Theorem environment {cf : checker_flags} sprop :
  @recover cf (@pcuic_positivity_criterion cf checker) _ -> sprop = use_sprop ->
  direct_kernel_assumptions ->
  @direct_kernel_environment_certificate checker lean_template_guard sprop.
Proof.
  intros recover flags kernel.
  exact (certify_direct_blocks sprop (blocks recover kernel) flags kernel).
Qed.

Import B.U D D.L.

Theorem solutions {cf : checker_flags} {gc : GuardChecker} : guard_solutions_at (base:=gc) checker.
Proof.
  intros Σ φ hm hpb hbm hu nd Γ mf hp.
  have ok : accepts (Σ,φ) mf = true := hp.2.1.
  unfold accepts in ok. destruct (align mf) eqn:route.
  - unfold F.fallbackb in ok. cbn [fst] in ok.
    destruct (skeleton_accepted Σ mf) eqn:structural.
    + refine (@structural_solution cf gc ModelNoInductives.no_positivity
        ModelNoInductives.no_positivity_stable Σ φ
        (mk_global_env Σ.(universes) [] Retroknowledge.empty) hm
        (wf_univs (cf:=cf) (gc:=gc)
          (pc:=ModelNoInductives.no_positivity) _ _ hu)
        eq_refl checker Γ mf (fun d => le_n _) _).
      destruct hp as (ctx & gd & ty & bd & wff & obs & dobs).
      refine (ctx, (gd, (ty, (bd, (wff, (_, dobs)))))).
      cbn [guard_obligations checker] in obs.
      unfold obligations, F.fallback_obs in obs. cbn [fst] in obs.
      now rw route structural in obs.
    + have wf0 := wf_univs (cf:=cf) (gc:=gc)
        (pc:=ModelNoInductives.no_positivity) _ Retroknowledge.empty hu.
      pose proof (@gm_guard_environment cf gc
        ModelNoInductives.no_positivity ModelNoInductives.no_positivity_stable (fun _ _ _ => True)
        (fun _ _ _ _ => I) Σ _ φ _ (env_gm _ hm) wf0 eq_refl) as env.
      refine (F.closed_solution (Σ,φ) _ env Γ mf hp ok (fun d => le_n _) _).
      change (@guard_obligations F.closed_replay (Σ,φ) mf = obligations (Σ,φ) mf).
      unfold obligations, F.fallback_obs. cbn [fst]. now rw route structural.
  - destruct (Base.independent mf) eqn:free.
    + refine (B.independent_solution (Σ,φ) _ Γ mf hp _).
      change (obligations (Σ,φ) mf = Base.steps mf).
      unfold obligations, Base.obligations. now rw route free.
    + refine (Methods.method_structural_solution_for Σ φ hm hpb hbm hu nd Γ mf hp (fun d => le_n _) _).
      change (obligations (Σ,φ) mf = MethodStructural.obligations Σ mf).
      unfold obligations, Base.obligations. now rw route free.
Qed.

Definition model {cf : checker_flags} :=
  @direct_model_for cf checker (fun _ _ _ h => h) (fun _ d => le_n _) solutions.
Definition consistency {cf : checker_flags} :=
  @direct_consistency_for cf checker (fun _ _ _ h => h) (fun _ d => le_n _) solutions.
Definition empty_inductive {cf : checker_flags} :=
  @direct_empty_for cf checker (fun _ _ _ h => h) (fun _ d => le_n _) solutions.
End AutomaticNested.
