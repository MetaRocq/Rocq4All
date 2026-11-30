(* Distributed under the terms of the MIT license. *)
(** Conversion requests carry encoded operands and immutable free declarations.
    Head reduction and binder opening keep the operands in that representation. *)
From Stdlib Require Import List Bool PeanoNat.
From Equations.Prop Require Import DepElim.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
  PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph
  UntypedConversionSoundness UntypedConversionStepSoundness UntypedNeutralSoundness
  UntypedSource UntypedCaseAssembly.
From MetaRocq.Common Require Import BasicAst Kernames Universes Reflect config.
From MetaRocq.Utils Require Import MRSquash PartialFixpoint.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.Template Require Import TemplateSyntaxSharing.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateSyntaxEquality TemplateNatLiteralComparison.
From MetaRocq.SafeChecker Require Import TemplateLNKernelReadback TemplateLNKernelSubstitution
  TemplateConversion TemplateConversionTwoContexts TemplateConversionSplitNeutrals
  TemplateConversionFoundations TemplateConversionBackend
  TemplateConversionEnvironmentModel.
From Partial Require Import Util Partial PFix.
Import ListNotations.

Module TemplateLNKernelConversion.
Module K := TemplateLNKernelReadback.
Module H := TemplateLNKernelSubstitution.

Inductive request :=
| compare (locals : K.context) (left right : K.term)
| compare_neutral (locals : K.context) (left right : K.term).

Local Definition comparison_tree := orec request (fun _ => option bool) (option bool).

Local Definition compare_child locals left right : comparison_tree :=
  o_rec (compare locals left right) o_ret.

Local Definition under_binder locals name domain left right : comparison_tree :=
  let size := length locals in
  compare_child (TemplateBasicAst.mkdecl name None (K.encode domain) :: locals)
    (K.open_binder size (K.encode left)) (K.open_binder size (K.encode right)).

Local Definition and_then (first : request) (next : unit -> comparison_tree) : comparison_tree :=
  o_rec first (fun result =>
    match result with
    | Some true => next tt
    | _ => o_ret result
    end).

Local Fixpoint compare_arguments locals (left right : list Ast.term) : comparison_tree :=
  match left, right with
  | [], [] => o_ret (Some true)
  | x :: xs, y :: ys =>
      and_then (compare locals (K.encode x) (K.encode y))
        (fun _ => compare_arguments locals xs ys)
  | _, _ => o_ret (Some false)
  end.

Local Definition compare_neutral_step universes locals (lhs rhs : K.term) : comparison_tree :=
  match K.syntax lhs, K.syntax rhs with
  | Ast.tRel i, Ast.tRel j => o_ret (Some (Nat.eqb i j))
  | Ast.tConst kn u, Ast.tConst kn' u' =>
      o_ret (if ReflectEq.eqb kn kn' then template_instance_compare universes u u' else Some false)
  | Ast.tInd i u, Ast.tInd j v =>
      o_ret (if ReflectEq.eqb i j then template_masked_compare universes i u v else Some false)
  | Ast.tConstruct i k u, Ast.tConstruct j l v =>
      o_ret (if ReflectEq.eqb i j && Nat.eqb k l
        then template_masked_compare universes i u v else Some false)
  | Ast.tProj p lhs, Ast.tProj q rhs =>
      if ReflectEq.eqb p q then o_rec (compare_neutral locals (K.encode lhs) (K.encode rhs)) o_ret
      else o_ret (Some false)
  | Ast.tApp f xs, Ast.tApp g ys =>
      if Nat.eqb (length xs) (length ys) then
        match Untyped.global_heads universes f g with
        | Some (Some true) => compare_arguments locals xs ys
        | Some answer => o_ret answer
        | None => and_then (compare_neutral locals (K.encode f) (K.encode g))
                    (fun _ => compare_arguments locals xs ys)
        end
      else o_ret (Some false)
  | Ast.tArray u xs d A, Ast.tArray v ys e B =>
      match template_instance_compare universes [u] [v] with
      | Some true =>
          and_then (compare locals (K.encode A) (K.encode B)) (fun _ =>
          and_then (compare locals (K.encode d) (K.encode e)) (fun _ =>
            compare_arguments locals xs ys))
      | answer => o_ret answer
      end
  | _, _ => o_ret None
  end.

Local Definition compare_residuals universes locals (left right : K.term) : comparison_tree :=
  if eqb_template_term (K.syntax left) (K.syntax right) then o_ret (Some true)
  else match K.syntax left, K.syntax right with
  | Ast.tSort s, Ast.tSort t => o_ret (template_sort_compare universes s t)
  | Ast.tProd na A B, Ast.tProd nb C D =>
      if ReflectEq.eqb na.(binder_relevance) nb.(binder_relevance) then
        and_then (compare locals (K.encode A) (K.encode C))
          (fun _ => under_binder locals na A B D)
      else o_ret (Some false)
  | Ast.tLambda na A b, Ast.tLambda _ _ c => under_binder locals na A b c
  | Ast.tLambda na A b, _ => under_binder locals na A b (H.eta_body right)
  | _, Ast.tLambda na A c => under_binder locals na A (H.eta_body left) c
  | _, _ => compare_neutral_step universes locals left right
  end.

Local Definition compare_step declarations universes unfolds (q : request) : comparison_tree :=
  match q with
  | compare_neutral locals lhs rhs => compare_neutral_step universes locals lhs rhs
  | compare locals lhs rhs =>
      match H.term_relevance declarations locals lhs with
      | Some Irrelevant => o_ret (Some true)
      | None => o_ret None
      | Some Relevant =>
          if eqb_template_term (K.syntax lhs) (K.syntax rhs) then o_ret (Some true)
          else if template_native_disjoint (K.syntax lhs) (K.syntax rhs) then o_ret (Some false)
          else match H.term_relevance declarations locals rhs with
          | Some Relevant =>
            let left_head := H.reduce_head declarations universes unfolds locals Relevant lhs in
            let right_head := H.reduce_head declarations universes unfolds locals Relevant rhs in
            o_grd (defined left_head) (fun l =>
            o_grd (defined right_head) (fun r =>
            compare_residuals universes locals (value left_head l) (value right_head r)))
          | _ => o_ret None
          end
      end
  end.

(** [None] leaves the comparison unresolved. This entry records individual
    conversion calls and never executes a Template comparison. *)
Definition run declarations universes unfolds locals left right : partial (option bool) :=
  @computational_pfix request (fun _ => option bool)
    (compare_step declarations universes unfolds) (compare locals left right).

Section Soundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}.
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation completed := (template_completed_backend declarations universes).

Local Definition reply_sound (q : request) (r : option bool) : Prop :=
  match q with
  | compare locals lhs rhs =>
      forall Γ t u, locals = K.read_context Γ ->
        lhs = K.read (length Γ) t -> rhs = K.read (length Γ) u ->
        comparison_sound (Σ := Σ) Γ t u r
  | compare_neutral locals lhs rhs =>
      forall Γ t u, locals = K.read_context Γ ->
        lhs = K.read (length Γ) t -> rhs = K.read (length Γ) u ->
        neutral_sound (Σ := Σ) Γ t u r
  end.

Inductive conversion_returns : comparison_tree -> option bool -> Prop :=
| conversion_ret r : conversion_returns (o_ret r) r
| conversion_guard (P : hProp) next result (evidence : P) :
    conversion_returns (next evidence) result ->
    conversion_returns (o_grd P next) result
| conversion_call q next answer result :
    reply_sound q answer ->
    conversion_returns (next answer) result ->
    conversion_returns (o_rec q next) result.

Derive Signature for conversion_returns.

Local Lemma equal_read_sound Γ t u :
  eqb_template_term (K.syntax (K.read (length Γ) t))
    (K.syntax (K.read (length Γ) u)) = true ->
  comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  intro equal.
  pose proof (ReflectEq.eqb_eq (H := template_term_reflect) _ _ equal) as same.
  apply (f_equal K.encode) in same.
  change (K.read (length Γ) t = K.read (length Γ) u) in same.
  apply (f_equal (K.close (length Γ))) in same.
  rewrite !K.close_read in same. subst u.
  apply (shortcut_sound wfΣ hInj hHeads hNorm hComparison).
  apply TemplateConversionTwoContextsProgress.template_partial_shortcut_reflexive.
Qed.

Local Lemma return_sound_value (v result : option bool) :
  conversion_returns (o_ret v) result -> v = result.
Proof. intro execution. now depelim execution. Qed.

Local Lemma guard_returns (P : hProp) next result :
  conversion_returns (o_grd P next) result ->
  exists evidence : P, conversion_returns (next evidence) result.
Proof. intro execution. depelim execution. eauto. Qed.

Local Lemma binder_reply Γ na domain lhs rhs result :
  conversion_returns
    (under_binder (K.read_context Γ) na (K.syntax (K.read (length Γ) domain))
      (K.syntax (K.read_at (length Γ) 1 lhs))
      (K.syntax (K.read_at (length Γ) 1 rhs))) result ->
  comparison_sound (Σ := Σ) (Ast.Env.vass na domain :: Γ) lhs rhs result.
Proof.
  unfold under_binder, compare_child.
  rewrite K.read_context_length.
  change (conversion_returns
    (o_rec (compare (K.read_context (Ast.Env.vass na domain :: Γ))
      (K.open_binder (length Γ) (K.read_at (length Γ) 1 lhs))
      (K.open_binder (length Γ) (K.read_at (length Γ) 1 rhs))) o_ret) result -> comparison_sound (Σ := Σ) (Ast.Env.vass na domain :: Γ) lhs rhs result).
  rewrite !K.open_binder_read.
  intro evaluated. depelim evaluated.
  apply return_sound_value in evaluated. subst result.
  exact (H (Ast.Env.vass na domain :: Γ) lhs rhs eq_refl eq_refl eq_refl).
Qed.

Local Lemma argument_replies Γ xs ys :
  conversion_returns (compare_arguments (K.read_context Γ)
    (map (K.map_free (K.name_index (length Γ)) 0) xs)
    (map (K.map_free (K.name_index (length Γ)) 0) ys)) (Some true) ->
  returns_under declarations universes (sound_request (Σ := Σ) (declarations := declarations)) (Untyped.all_conv Γ xs ys) (Some true).
Proof.
  induction xs as [|x xs IH] in ys |- *; destruct ys as [|y ys];
    cbn [map compare_arguments Untyped.all_conv]; intro execution.
  - constructor.
  - apply return_sound_value in execution. discriminate.
  - apply return_sound_value in execution. discriminate.
  - unfold and_then in execution. depelim execution.
    destruct answer as [[|]|]; try (apply return_sound_value in execution; discriminate).
    unfold Untyped.and_then, Untyped.conv, Untyped.bind.
    eapply under_call.
    + exact (H Γ x y eq_refl eq_refl eq_refl).
    + now apply IH.
Qed.

Context (translated :
  trans_global_decls (PCUICEnvironment.declarations (fst Σ)) = Some declarations).

Local Lemma names_compare (Γ : Ast.Env.context) i j :
  Nat.eqb (K.name_index (length Γ) i) (K.name_index (length Γ) j) = Nat.eqb i j.
Proof.
  destruct (Nat.eqb i j) eqn:equal.
  - apply Nat.eqb_eq in equal. subst. apply Nat.eqb_refl.
  - apply Nat.eqb_neq in equal. apply Nat.eqb_neq. intro same.
    apply (f_equal (K.relative_index (length Γ))) in same.
    now rewrite !K.relative_name_index in same.
Qed.

Local Lemma neutral_replies Γ t u :
  conversion_returns
    (compare_neutral_step universes (K.read_context Γ)
      (K.read (length Γ) t) (K.read (length Γ) u)) (Some true) ->
  returns_under declarations universes
    (sound_request (Σ := Σ) (declarations := declarations))
    (Untyped.neutral_step declarations universes Γ t u) (Some true).
Proof.
  unfold Untyped.neutral_step, compare_neutral_step.
  destruct (_ && _ && _) eqn:shortcut; [intro; constructor|].
  destruct t as [n|name|key es|s|t kind T|na T B|na T b|na v T b|f xs
    |kn uu|ii uu|ii idx uu|ci pr recv branches|p t|defs k|defs k|w|x|str|uu xs d T|ii numeral];
  destruct u as [n0|name0|key0 es0|s0|u kind0 U|nb U D|nb U c|nb v0 U c|g ys
    |kn0 vv|jj vv|jj idx0 vv|ci0 pr0 recv0 branches0|p0 u|defs0 l|defs0 l|w0|x0|str0|vv ys e U|jj numeral0];
    cbn [compare_neutral_step K.read K.read_at K.syntax K.map_free_shared syntax_equal
      K.map_free K.map_free_step];
    try (intros execution; apply return_sound_value in execution; discriminate).
  - rewrite !Nat.sub_0_r.
    rewrite (proj2 (Nat.ltb_ge n 0) (Nat.le_0_l n)),
      (proj2 (Nat.ltb_ge n0 0) (Nat.le_0_l n0)).
    cbn [Nat.add]. rewrite names_compare.
    intro execution. apply return_sound_value in execution. rewrite execution. constructor.
  - rewrite !length_map.
    destruct (Nat.eqb (length xs) (length ys)); [|intro execution; inversion execution].
    (* Head classification does not inspect binder indices. *)
    assert (heads : Untyped.global_heads universes
      (K.map_free (K.name_index (length Γ)) 0 f) (K.map_free (K.name_index (length Γ)) 0 g) =
      Untyped.global_heads universes f g) by (destruct f, g; reflexivity).
    rewrite heads.
    destruct (Untyped.global_heads universes f g) as [[[|]|]|];
      try solve [intro execution; apply return_sound_value in execution; discriminate].
    + apply argument_replies.
    + unfold and_then. intro execution. depelim execution.
      destruct answer as [[|]|]; try (apply return_sound_value in execution; discriminate).
      unfold Untyped.and_then, Untyped.neutral, Untyped.bind.
      eapply under_call.
      * exact (H Γ f g eq_refl eq_refl eq_refl).
      * now apply argument_replies.
  - intro execution. apply return_sound_value in execution. rewrite execution. constructor.
  - intro execution. apply return_sound_value in execution. rewrite execution. constructor.
  - intro execution. apply return_sound_value in execution. rewrite execution. constructor.
  - destruct (ReflectEq.eqb p p0); [|intro execution; inversion execution].
    intro execution. depelim execution. apply return_sound_value in execution. subst answer.
    unfold Untyped.neutral. eapply under_call.
    + exact (H Γ t u eq_refl eq_refl eq_refl).
    + constructor.
  - destruct (template_instance_compare universes [uu] [vv]) as [[|]|] eqn:instances;
      try solve [intro execution; apply return_sound_value in execution; discriminate].
    unfold and_then. intro execution. depelim execution.
    destruct answer as [[|]|]; try (apply return_sound_value in execution; discriminate).
    depelim execution.
    destruct answer as [[|]|]; try (apply return_sound_value in execution; discriminate).
    unfold Untyped.and_then, Untyped.conv, Untyped.bind, Untyped.pure.
    eapply under_call; [eapply H; reflexivity|].
    eapply under_call; [eapply H0; reflexivity|].
    now apply argument_replies.
Qed.

Local Lemma neutral_step_reply Γ t u result :
  conversion_returns
    (compare_neutral_step universes (K.read_context Γ)
      (K.read (length Γ) t) (K.read (length Γ) u)) result ->
  neutral_sound (Σ := Σ) Γ t u result.
Proof.
  intros execution ->.
  refine (neutral_step_sound wfΣ hInj hHeads hNorm hComparison
    (declarations := declarations) (backend := completed) _ Γ t u (Some true) _ eq_refl).
  - apply (untyped_case_sound wfΣ hInj hHeads hNorm hComparison).
    exact (completed_untyped_source wfΣ hInj hHeads hNorm hComparison declarations translated).
  - now apply neutral_replies.
Qed.

Local Lemma residuals_sound Γ t u result :
  conversion_returns
    (compare_residuals universes (K.read_context Γ)
      (K.read (length Γ) t) (K.read (length Γ) u)) result ->
  comparison_sound (Σ := Σ) Γ t u result.
Proof.
  unfold compare_residuals.
  destruct (eqb_template_term (K.syntax (K.read (length Γ) t))
    (K.syntax (K.read (length Γ) u))) eqn:equal.
  { intro execution. apply return_sound_value in execution. subst result.
    now apply equal_read_sound. }
  destruct t, u; cbn [K.read K.read_at K.syntax K.map_free_shared syntax_equal
    K.map_free K.map_free_step];
    try (intros execution; apply return_sound_value in execution; subst result; discriminate).
  all: try solve [
    intro execution; apply return_sound_value in execution; subst result;
    apply (sort_head_sound wfΣ hInj hHeads hNorm hComparison
      (declarations := declarations) (backend := completed)); constructor].
  all: try solve [
    destruct (ReflectEq.eqb na.(binder_relevance) na0.(binder_relevance)) eqn:relevance;
    [|intros execution; apply return_sound_value in execution; subst result; discriminate];
    unfold and_then; intro execution; depelim execution;
    destruct answer as [[|]|]; try (apply return_sound_value in execution; subst result; discriminate);
    eapply (product_head_sound wfΣ hInj hNorm hComparison
      (declarations := declarations) (backend := completed));
    cbn [Untyped.head_step]; rewrite relevance;
    unfold Untyped.and_then, Untyped.conv, Untyped.bind;
    eapply under_call;
      [cbn [sound_request]; exact (H Γ t1 u1 eq_refl eq_refl eq_refl)
      |eapply under_call; [cbn [sound_request]; eapply binder_reply; exact execution|constructor]]].
  all: try solve [
    intros execution;
    exact (neutral_convertible_sound wfΣ hInj hHeads hNorm hComparison
      (neutral_step_reply _ _ _ _ execution))].
  all: intros execution;
    apply (lambda_head_sound wfΣ hInj hHeads hNorm hComparison
      (declarations := declarations) (backend := completed)); [reflexivity|];
    cbn [Untyped.head_step Untyped.conv];
    eapply under_call;
      [cbn [sound_request]; eapply binder_reply;
        try rewrite <- H.eta_body_read; exact execution
      |constructor].
Qed.

Local Lemma step_sound unfolds q result :
  conversion_returns (compare_step declarations universes unfolds q) result ->
  reply_sound q result.
Proof.
  destruct q as [locals lhs rhs|locals lhs rhs].
  2: { intros execution Γ t u -> -> ->. now apply neutral_step_reply. }
  intros execution Γ t u -> -> -> accepted Γ' left right -> -> ->.
  subst result. intros A B left_typed right_typed comparable.
  pose proof (template_completed_environment_view wfΣ declarations translated) as view.
  pose proof (template_constants_of_translation wfΣ translated) as constants.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) left_typed) as [sA sorted_left].
  change (conversion_returns (compare_step declarations universes unfolds
    (compare (K.read_context (trans_local Γ')) (K.read (length (trans_local Γ')) (trans left))
      (K.read (length (trans_local Γ')) (trans right)))) (Some true)) in execution.
  unfold trans_local at 2 3 in execution. rewrite !length_map in execution.
  cbn [compare_step] in execution.
  rewrite (H.term_relevance_typed wfΣ hInj hNorm declarations Γ' left A sA view
    left_typed sorted_left) in execution.
  destruct (relevance_of_sort sA) eqn:left_relevance.
  2: {
    assert (proof_sort : Sort.is_sprop sA = true) by (destruct sA; cbn [relevance_of_sort relevance_of_family Sort.to_family Sort.is_sprop] in *; congruence).
    exact (irrelevance_sound wfΣ hInj hNorm hComparison Γ' left right A B A sA
      left_typed right_typed comparable left_typed sorted_left proof_sort). }
  destruct (eqb_template_term (K.syntax (K.read (length Γ') (trans left)))
    (K.syntax (K.read (length Γ') (trans right)))) eqn:equal.
  { pose proof (equal_read_sound (trans_local Γ') (trans left) (trans right)) as sound.
    rewrite trans_local_length in sound.
    exact (sound equal eq_refl Γ' left right eq_refl eq_refl eq_refl
      A B left_typed right_typed comparable). }
  destruct (template_native_disjoint (K.syntax (K.read (length Γ') (trans left)))
    (K.syntax (K.read (length Γ') (trans right)))).
  { apply return_sound_value in execution. discriminate. }
  destruct (annotated_typing_boundary (wfΣ := wfΣ) right_typed) as [sB sorted_right].
  rewrite (H.term_relevance_typed wfΣ hInj hNorm declarations Γ' right B sB view
    right_typed sorted_right) in execution.
  destruct (relevance_of_sort sB) eqn:right_relevance.
  2: { apply return_sound_value in execution. discriminate. }
  assert (relevant_left : Sort.is_sprop sA = false) by (destruct sA; cbn [relevance_of_sort relevance_of_family Sort.to_family Sort.is_sprop] in *; congruence).
  assert (relevant_right : Sort.is_sprop sB = false) by (destruct sB; cbn [relevance_of_sort relevance_of_family Sort.to_family Sort.is_sprop] in *; congruence).
  apply guard_returns in execution as [lhs_ready execution].
  apply guard_returns in execution as [rhs_ready execution].
  assert (lhs_observed : _ ↦ value _ lhs_ready)
    by exact (conj lhs_ready (fun ready => unique_value _ ready lhs_ready)).
  assert (rhs_observed : _ ↦ value _ rhs_ready)
    by exact (conj rhs_ready (fun ready => unique_value _ ready rhs_ready)).
  destruct (H.reduce_head_typed_result wfΣ hInj hHeads hNorm declarations universes
    unfolds Γ' left A sA _ constants view left_typed sorted_left relevant_left lhs_observed)
    as [[lhs [lhs_encoded lhs_conversion]]].
  destruct (H.reduce_head_typed_result wfΣ hInj hHeads hNorm declarations universes
    unfolds Γ' right B sB _ constants view right_typed sorted_right relevant_right rhs_observed)
    as [[rhs [rhs_encoded rhs_conversion]]].
  rewrite lhs_encoded, rhs_encoded in execution.
  eapply (comparable_join_conversions wfΣ hInj hNorm comparable left_typed right_typed
    lhs_conversion rhs_conversion).
  assert (sound : comparison_sound (Σ := Σ) (trans_local Γ') (trans lhs) (trans rhs) (Some true)).
  { apply residuals_sound. now rewrite trans_local_length. }
  exact (sound eq_refl Γ' lhs rhs eq_refl eq_refl eq_refl A B
    (snd (conv_typing wfΣ _ _ _ _ lhs_conversion)) (snd (conv_typing wfΣ _ _ _ _ rhs_conversion)) comparable).
Qed.

Local Lemma graph_replies_sound unfolds q tree result :
  @orec_graph request (fun _ => option bool) (compare_step declarations universes unfolds)
    q tree result -> conversion_returns tree result.
Proof.
  intro execution. induction execution.
  - constructor.
  - econstructor. eassumption.
  - econstructor; [eapply step_sound|]; eassumption.
Qed.

Theorem run_sound unfolds Γ lhs rhs result :
  run declarations universes unfolds (K.read_context Γ)
    (K.read (length Γ) lhs) (K.read (length Γ) rhs) ↦ result ->
  comparison_sound (Σ := Σ) Γ lhs rhs result.
Proof.
  intro execution. unfold run in execution.
  set (q := compare (K.read_context Γ) (K.read (length Γ) lhs) (K.read (length Γ) rhs)) in *.
  pose proof (proj2 (computational_pfix_graph_iff
    (compare_step declarations universes unfolds) q result) execution) as evaluated.
  pose proof (step_sound unfolds q result (graph_replies_sound unfolds q _ result evaluated)) as sound.
  exact (sound Γ lhs rhs eq_refl eq_refl eq_refl).
Qed.

Theorem run_sorted_sound unfolds Γ lhs rhs sLeft sRight :
  typing Σ Γ lhs (tSort sLeft) -> typing Σ Γ rhs (tSort sRight) ->
  run declarations universes unfolds (K.read_context (trans_local Γ))
    (K.read (length Γ) (trans lhs)) (K.read (length Γ) (trans rhs)) ↦ Some true ->
  ∥ PCUICConversionChain.Chain Σ Γ lhs rhs ∥.
Proof.
  intros left_sorted right_sorted execution.
  assert (observed : run declarations universes unfolds (K.read_context (trans_local Γ))
    (K.read (length (trans_local Γ)) (trans lhs))
    (K.read (length (trans_local Γ)) (trans rhs)) ↦ Some true).
  { now rewrite trans_local_length. }
  pose proof (run_sound unfolds _ _ _ _ observed) as sound.
  refine (sound eq_refl Γ lhs rhs eq_refl eq_refl eq_refl
    (tSort sLeft) (tSort sRight) left_sorted right_sorted (inl (inr _))).
  exists sLeft, sRight. exact (eq_refl, eq_refl).
Qed.

End Soundness.
End TemplateLNKernelConversion.
