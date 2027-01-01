(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List Bool.
From MetaRocq.Common Require Import BasicAst Universes config.
From MetaRocq.Utils Require Import ReflectEq MRSquash MRProd All_Forall.
From MetaRocq.Utils Require MRList.
From MetaRocq.Template Require Import TemplateSyntaxSharing.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.PCUIC Require Import PCUICConversionBoundary PCUICAst PCUICTyping
  PCUICGuardSpecification PCUICCumulativitySpec PCUICPrimitiveFree PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICChainCollapse PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateBidirectional
  TemplateRecursiveTyping TemplateDirectCheckEliminations TemplateDirectConversionModel
  TemplateConversionLazyDeltaCorrectness
  TemplateConversionFoundations TemplateDirectCheck TemplateConversionCumulSound
  TemplateDirectViewTyping.
From MetaRocq.SafeChecker Require TemplateLNReferenceLeaves TemplateLNKernelSubstitution
  TemplateLNKernelReadback PCUICRaiseLift TemplateLNKernelTyping TemplateAnnotationDerivation
  TemplateLNHeadTrace TemplateDirectReconstruction.
From Partial Require Import Util Partial.
Import ListNotations.
Import TemplateLazyDeltaCorrectness.

Module LN := TemplateLNKernelTyping.TemplateLNKernelTyping.
Module K := TemplateLNKernelReadback.TemplateLNKernelReadback.
Module H := TemplateLNKernelSubstitution.TemplateLNKernelSubstitution.
Module AD := TemplateAnnotationDerivation.
Module HT := TemplateLNHeadTrace.
Module DR := TemplateDirectReconstruction.DirectReconstruction.

Local Open Scope type_scope.
Section RecursiveTrace.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (declarations : Ast.Env.global_declarations)
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst Σ)) = Some declarations)
  (unfolds : TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.conversion_policy)
  (unfolds_valid : forall valid_instance,
    (forall univs inst, valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst) ->
    TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.policy_valid
      (Σ := Σ) (declarations := declarations) valid_instance unfolds).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation encoded_context Γ := (K.read_context (trans_local Γ)).
Local Abbreviation quoted Γ t := (K.read (length (trans_local Γ)) (trans t)).





Context (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (valid_instance_spec : forall univs inst,
    valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
  (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s).

Local Abbreviation reconstructs :=
  (@AD.annotation_derivation cf gc Σ declarations (completed_direct_signatures declarations) valid_instance).
Local Abbreviation traced :=
  (@HT.positive_reconstruction cf gc Σ declarations (completed_direct_signatures declarations) valid_instance).

Local Lemma sort_with_trace Γ raw erased inferred s :
  traced Γ raw erased inferred ->
  LN.infer_sort declarations universes unfolds (encoded_context Γ) inferred ↦ Some s ->
  ∥ {t : term & (Σ ⨾ Γ ⊢ t : tSort s) × (trans t = erased) ×
    reconstructs (ej_sort Γ raw t s)} ∥.
Proof.
  intros inference observation. unfold LN.infer_sort in observation.
  destruct (LN.bind_some_observation _ _ _ observation) as [encoded [computed exposed]].
  destruct (inference _ computed) as [[t [A [typed [same [-> trace]]]]]].
  assert (retyped : ∥ Σ ⨾ Γ ⊢ t : tSort s ∥).
  { eapply (LN.exposed_sort_retype wfΣ hInj hHeads hNorm hComparison declarations translated unfolds); [exact typed|].
    unfold LN.infer_sort. eapply LN.bind_some_join; [apply hasdef_ret|exact exposed]. }
  destruct retyped as [sorted].
  apply sq. exists t. split; [exact sorted|]. split; [exact same|].
  now eapply AD.sorting.
Qed.

Local Definition signature_subterm_traced (ready : nat -> context -> Prop)
    (view : Ast.term -> Ast.term) (encode : nat -> Ast.term -> Ast.term) infer raw :=
  forall Γ depth, ready depth Γ -> wf_local Σ Γ ->
  traced Γ raw (view raw) (infer depth (encode depth raw) (encoded_context Γ)).

Local Fixpoint signature_subterms_traced ready view encode infer (raw : Ast.term) : Prop :=
  let sound := signature_subterm_traced ready view encode infer in
  match raw with
  | Ast.tProd _ A B => sound A /\ sound B /\ signature_subterms_traced ready view encode infer B
  | Ast.tLetIn _ b A t => sound A /\ sound b /\ signature_subterms_traced ready view encode infer t
  | Ast.tCast t _ A => sound A /\ signature_subterms_traced ready view encode infer t
  | _ => True
  end.

Local Definition signature_inference_traced Γ original raw position inferred :=
  forall result residual, inferred ↦ Some (result, residual) ->
  ∥ { t : term & { A : term & (Σ ⨾ Γ ⊢ t : A) × (trans t = raw) ×
      (result = quoted Γ A) × (fix_result_sort position t = Some residual) ×
      reconstructs (ej_infer Γ original t A) } } ∥.

Lemma infer_signature_traced
    (disabled : use_cumulativity = false)
    (ready : nat -> context -> Prop)
    (ready_under : forall depth Γ d, ready depth Γ -> ready (S depth) (d :: Γ))
    (view : Ast.term -> Ast.term) (encode : nat -> Ast.term -> Ast.term)
    infer read with_casts
    (read_ok : forall depth Γ t, ready depth Γ ->
      read depth (encoded_context Γ) (encode depth t) = K.read (length (trans_local Γ)) (view t))
    (encode_prod : forall depth na A B,
      encode depth (Ast.tProd na A B) = Ast.tProd na (encode depth A) (encode (S depth) B))
    (encode_let : forall depth na b A t,
      encode depth (Ast.tLetIn na b A t) = Ast.tLetIn na (encode depth b) (encode depth A) (encode (S depth) t))
    (encode_cast : forall depth t kind A,
      encode depth (Ast.tCast t kind A) = Ast.tCast (encode depth t) kind (encode depth A))
    (encode_other : forall depth t,
      (match t with Ast.tProd _ _ _ | Ast.tLetIn _ _ _ _ | Ast.tCast _ _ _ => False | _ => True end) ->
      match encode depth t with Ast.tProd _ _ _ | Ast.tLetIn _ _ _ _ | Ast.tCast _ _ _ => False | _ => True end)
    (view_prod : forall na A B, view (Ast.tProd na A B) = Ast.tProd na (view A) (view B))
    (view_let : forall na b A t, view (Ast.tLetIn na b A t) = Ast.tLetIn na (view b) (view A) (view t))
    (view_cast : with_casts = true -> forall t kind A, view (Ast.tCast t kind A) = view t)
    (view_cast_target : with_casts = true -> forall A, view A = direct_cast_view declarations valid_instance A) :
  forall raw Γ depth position,
  ready depth Γ -> wf_local Σ Γ ->
  signature_subterms_traced ready view encode infer raw ->
  signature_inference_traced Γ raw (view raw) position
    (LN.infer_signature declarations universes unfolds valid_sort valid_instance infer read with_casts
      depth (encode depth raw) (encoded_context Γ) position).
Proof.
  fix IH 1. intros raw Γ depth position scope wfΓ subterms result residual observed.
  destruct raw as [i|name|key args|s|subject kind A|na A B|na A body|na value A body|f args
    |kn u|ind u|ind ctor u|ci p c branches|p c|defs idx|defs idx|w|x|str|u values default A|ind idx|names payload expansion].
  all: try solve [
    lazymatch type of observed with context [LN.infer_signature _ _ _ _ _ _ _ _ _ (?encoding ?depth_arg ?node) _ _] =>
      pose proof (encode_other depth node I) as shape;
      destruct (encode depth node) eqn:encoded in observed;
      rewrite encoded in shape; cbn in shape; try contradiction;
      cbn [LN.infer_signature] in observed;
      apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed; discriminate
    end].
  - rewrite encode_cast in observed. cbn [LN.infer_signature] in observed.
    destruct with_casts eqn:enabled in observed;
      [|apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed; discriminate].
    destruct subterms as [target_sound operand_sound].
    destruct (LN.bind_some_observation _ _ _ observed) as [s [sorted next]].
    destruct (sort_with_trace _ _ _ _ _ (target_sound Γ depth scope wfΓ) sorted) as [[U [typedU [erasedU traceU]]]].
    destruct (LN.bind_some_observation _ _ _ next) as [[ty r] [computed continued]].
    rewrite <- enabled in computed.
    destruct (IH subject Γ depth position scope wfΓ operand_sound _ _ computed)
      as [[t [T [typed [erased [-> [read_sort trace_term]]]]]]].
    destruct (LN.bind_some_observation _ _ _ continued) as [[] [checked returned]].
    rewrite (read_ok depth Γ A scope), <- erasedU in checked, returned.
    pose proof (sortedT := annotated_typing_boundary (wfΣ := wfΣ) typed).
    destruct sortedT as [sT sortedT].
    destruct (LN.check_returned_type_sound wfΣ hInj hHeads hNorm hComparison declarations translated unfolds unfolds_valid _ _ valid_instance_spec valid_sort_spec _ _ _ _ _
      sortedT typedU checked) as [raised].
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned. injection returned as <- <-.
    apply sq. exists t, U. split.
    + exact (chain_retype wfΣ (PCUICRaiseLift.raise_noncumulative_chain wfΣ hNorm hInj hComparison
        disabled sortedT typedU raised) typed).
    + split; [now rewrite (view_cast enabled)|]. split; [reflexivity|].
      split; [exact read_sort|]. eapply AD.cast; [exact traceU|now rewrite <- (view_cast_target enabled)|].
      eapply AD.checking; [exact trace_term|now left|].
      exact (chain_retype wfΣ (PCUICRaiseLift.raise_noncumulative_chain wfΣ hNorm hInj hComparison
        disabled sortedT typedU raised) typed).
  - rewrite encode_prod in observed. cbn [LN.infer_signature] in observed.
    destruct subterms as [domain_sound [body_sound prefix_sound]].
    destruct (LN.bind_some_observation _ _ _ observed) as [sa [sorted next]].
    destruct (sort_with_trace _ _ _ _ _ (domain_sound Γ depth scope wfΓ) sorted) as [[X [typedX [erasedX traceX]]]].
    destruct (ReflectEq.eqb (relevance_of_sort sa) na.(binder_relevance)) eqn:rel in next;
      [|apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in next; discriminate].
    apply ReflectEq.eqb_eq in rel.
    assert (decl : lift_typing typing Σ Γ (j_vass_s na X sa)).
    { split; [exact tt|]. exists sa. split; [exact typedX|]. constructor. now split. }
    assert (wf_inner : wf_local Σ (vass na sa X :: Γ)) by (now apply All_local_env_snoc).
    pose proof (inner_scope := ready_under depth Γ (vass na sa X) scope).
    rewrite (read_ok depth Γ A scope), <- erasedX in next.
    replace (LN.extend (encoded_context Γ) na None (quoted Γ X)) with (encoded_context (vass na sa X :: Γ)) in next by reflexivity.
    destruct position as [|position].
    + destruct (LN.bind_some_observation _ _ _ next) as [sb [sortedB returned]].
      destruct (sort_with_trace _ _ _ _ _ (body_sound _ _ inner_scope wf_inner) sortedB) as [[Y [typedY [erasedY traceY]]]].
      apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned. injection returned as <- <-.
      apply sq. exists (tProd na sa sb X Y), (tSort (Sort.sort_of_product sa sb)).
      split; [now apply type_Prod|].
      split.
      * rewrite view_prod. cbn [trans]. now rewrite erasedX, erasedY.
      * split; [reflexivity|]. split; [reflexivity|]. now apply AD.product.
    + destruct (LN.bind_some_observation _ _ _ next) as [[ty r] [computed continued]].
      destruct (IH B _ _ _ inner_scope wf_inner prefix_sound _ _ computed)
        as [[Y [T [typedY [erasedY [-> [read_sort trace_term]]]]]]].
      destruct (LN.bind_some_observation _ _ _ continued) as [sb [sortedB returned]].
      destruct (LN.exposed_sort_retype wfΣ hInj hHeads hNorm hComparison declarations translated unfolds _ _ _ _ typedY sortedB) as [typedY'].
      apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned. injection returned as <- <-.
      apply sq. exists (tProd na sa sb X Y), (tSort (Sort.sort_of_product sa sb)).
      split; [now apply type_Prod|].
      split.
      * rewrite view_prod. cbn [trans]. now rewrite erasedX, erasedY.
      * split; [reflexivity|]. split; [exact read_sort|].
        apply AD.product; [exact traceX|]. now eapply AD.sorting.
  - rewrite encode_let in observed. cbn [LN.infer_signature] in observed.
    destruct subterms as [domain_sound [value_sound body_sound]].
    destruct (LN.bind_some_observation _ _ _ observed) as [sa [sorted next]].
    destruct (sort_with_trace _ _ _ _ _ (domain_sound Γ depth scope wfΓ) sorted) as [[X [typedX [erasedX traceX]]]].
    destruct (ReflectEq.eqb (relevance_of_sort sa) na.(binder_relevance)) eqn:rel in next;
      [|apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in next; discriminate].
    apply ReflectEq.eqb_eq in rel.
    rewrite (read_ok depth Γ A scope), <- erasedX in next.
    destruct (LN.bind_some_observation _ _ _ next) as [[] [checked continued]].
    destruct (HT.check_with_trace_sound wfΣ hInj hHeads hNorm hComparison declarations translated unfolds unfolds_valid
      valid_sort valid_instance valid_instance_spec valid_sort_spec _ _ _ _ _ _
      (value_sound Γ depth scope wfΓ) typedX checked) as [[v [typedv [erasedv tracev]]]].
    assert (decl : lift_typing typing Σ Γ (Judge (Some v) X (Some sa) (Some na.(binder_relevance)))).
    { split; [exact typedv|]. exists sa. split; [exact typedX|]. constructor. now split. }
    assert (wf_inner : wf_local Σ (vdef na sa v X :: Γ)) by (now apply All_local_env_snoc).
    pose proof (inner_scope := ready_under depth Γ (vdef na sa v X) scope).
    rewrite (read_ok depth Γ value scope), <- erasedv in continued.
    replace (LN.extend (encoded_context Γ) na (Some (quoted Γ v)) (quoted Γ X))
      with (encoded_context (vdef na sa v X :: Γ)) in continued by reflexivity.
    destruct (LN.bind_some_observation _ _ _ continued) as [[ty r] [computed returned]].
    destruct (IH body _ _ _ inner_scope wf_inner body_sound _ _ computed)
      as [[t [B [typed [erased [-> [read_sort trace_term]]]]]]].
    destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [sb sortedB].
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned. injection returned as <- <-.
    apply sq. exists (tLetIn na sa v X t B), (subst0 [v] B).
    split; [eapply type_LetIn; eassumption|].
    rewrite view_let. cbn [trans fix_result_sort]. rewrite erasedX, erasedv, erased, read_sort.
    split; [reflexivity|].
    split.
    + rewrite K.read_context_length, K.abstract_binder_read, <- erasedv.
      etransitivity; [exact (H.instantiate_read _ [trans v] (trans B))|].
      now rewrite trans_subst.
    + split; [reflexivity|]. now apply AD.binding.
Qed.

Local Definition recursive_signature_inference_traced Γ (d source : TemplateBasicAst.def Ast.term)
    require_result_sort inferred :=
  forall ty residual, inferred ↦ Some (ty, residual) ->
  ∥ { t : term & { A : term & (Σ ⨾ Γ ⊢ t : A) × (trans t = d.(TemplateBasicAst.dtype)) ×
      (ty = quoted Γ A) × (require_result_sort = true ->
        exists r, residual = Some r /\ fix_result_sort d.(TemplateBasicAst.rarg) t = Some r) ×
      reconstructs (ej_infer Γ source.(TemplateBasicAst.dtype) t A) } } ∥.

Lemma infer_recursive_signature_traced Γ d source is_cofix
    ordinary infer read with_casts depth raw :
  traced Γ source.(TemplateBasicAst.dtype) d.(TemplateBasicAst.dtype) (ordinary tt) ->
  (is_cofix = false -> use_cumulativity = false ->
    signature_inference_traced Γ source.(TemplateBasicAst.dtype) d.(TemplateBasicAst.dtype) d.(TemplateBasicAst.rarg)
      (LN.infer_signature declarations universes unfolds valid_sort valid_instance infer read with_casts
        depth raw (encoded_context Γ) d.(TemplateBasicAst.rarg))) ->
  recursive_signature_inference_traced Γ d source (negb (is_cofix || use_cumulativity))
    (LN.infer_recursive_signature declarations universes unfolds valid_sort valid_instance
      is_cofix ordinary infer read with_casts depth raw (encoded_context Γ) d.(TemplateBasicAst.rarg)).
Proof.
  intros ordinary_sound signature_sound ty residual observed.
  unfold LN.infer_recursive_signature in observed.
  change (template_use_cumulativity universes) with (@use_cumulativity cf) in observed.
  destruct (is_cofix || use_cumulativity) eqn:mode in observed |- *.
  - destruct (LN.bind_some_observation _ _ _ observed) as [inferred [computed returned]].
    destruct (ordinary_sound _ computed) as [[t [A [typed [erased [-> trace_term]]]]]].
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned. injection returned as <- <-.
    apply sq. exists t, A. split; [exact typed|]. split; [exact erased|].
    split; [reflexivity|]. split; [discriminate|exact trace_term].
  - apply orb_false_iff in mode as [fix_mode disabled].
    destruct (LN.bind_some_observation _ _ _ observed) as [[inferred r] [computed returned]].
    destruct (signature_sound fix_mode disabled _ _ computed) as [[t [A [typed [erased [-> [read_result trace_term]]]]]]].
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned. injection returned as <- <-.
    apply sq. exists t, A. split; [exact typed|]. split; [exact erased|].
    split; [reflexivity|]. split; [intros _; now exists r|exact trace_term].
Qed.

Section AlgorithmView.
Context (view : Ast.term -> Ast.term).
Local Abbreviation adapt := (TemplateBasicAst.map_def view view).

Definition signature_reconstruction Γ (raw : TemplateBasicAst.def Ast.term) (d : def sort term) :=
  reconstructs (ej_sort Γ raw.(TemplateBasicAst.dtype) d.(dtype) d.(dsort)).

Local Lemma check_recursive_types_traced Γ original types required reference :
  Forall2 (fun d inferred => recursive_signature_inference_traced Γ (adapt d) d required inferred)
    original types ->
  LN.check_recursive_types declarations universes unfolds (encoded_context Γ) required
    (LN.read_signatures Γ (map adapt original)) types reference ↦ Some tt ->
  ∥ { ds : mfixpoint &
        All_Forall.All2 direct_recursive_signature (map adapt original) ds ×
        All_Forall.All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ×
        LN.result_sort_reference (Σ := Σ) required reference ds ×
        All_Forall.All2 (signature_reconstruction Γ) original ds } ∥.
Proof.
  intro aligned. revert reference.
  induction aligned as [|d inferred ds rest typed aligned IH]; intros reference checked.
  - apply sq. exists []; split; [constructor|split; [constructor|]].
    split; [|constructor].
    intros _. exists (match reference with Some r => r | None => sProp end).
    split; [destruct reference; congruence|constructor].
  - cbn [LN.read_signatures map LN.check_recursive_types] in checked.
    destruct (LN.bind_some_observation _ _ _ checked) as [[ty residual] [inferred_type next]].
    destruct (typed _ _ inferred_type) as [[A [T [typedA [erased [-> [result_sort traced_type]]]]]]].
    destruct (LN.bind_some_observation _ _ _ next) as [s [sorted continued]].
    destruct (LN.exposed_sort_retype wfΣ hInj hHeads hNorm hComparison declarations translated unfolds _ _ _ _ typedA sorted) as [sortedA].
    cbn [TemplateBasicAst.map_def TemplateBasicAst.dname] in continued.
    destruct (ReflectEq.eqb (relevance_of_sort s) d.(TemplateBasicAst.dname).(binder_relevance))
      eqn:relevance in continued; [|apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in continued; discriminate].
    apply ReflectEq.eqb_eq in relevance.
    assert (can_continue : ∥ { out : mfixpoint & All_Forall.All2 direct_recursive_signature (map adapt ds) out ×
      All_Forall.All (on_def_type (lift_typing1 (typing Σ)) Γ) out ×
      (required = true -> exists common r,
        (forall expected, reference = Some expected -> common = expected) /\
        fix_result_sort d.(TemplateBasicAst.rarg) A = Some r /\ eq_sort Σ r common /\
        List.Forall (fun (x : def sort term) => exists r',
          fix_result_sort x.(rarg) x.(dtype) = Some r' /\ eq_sort Σ r' common) out) ×
        All_Forall.All2 (signature_reconstruction Γ) ds out } ∥).
    { destruct required.
      - destruct (result_sort eq_refl) as [r [-> read]].
        unfold template_check_fix_result_sort in continued.
        destruct reference as [expected|].
        + destruct (template_sort_compare universes expected r) as [[|]|] eqn:compared in continued;
            try solve [apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in continued; discriminate].
          destruct (IH _ continued) as [[out [same [types [common traces]]]]].
          destruct (common eq_refl) as [s' [reference' sorts]].
          specialize (reference' expected eq_refl). subst s'.
          apply sq. exists out. split; [exact same|split; [exact types|]]. split; [|exact traces].
          intros _. exists expected, r. repeat split; try assumption.
          * congruence.
          * symmetry. exact (template_sort_compare_sound Σ _ _ compared).
        + destruct (IH _ continued) as [[out [same [types [common traces]]]]].
          destruct (common eq_refl) as [s' [reference' sorts]].
          specialize (reference' r eq_refl). subst s'.
          apply sq. exists out. split; [exact same|split; [exact types|]]. split; [|exact traces].
          intros _. exists r, r. repeat split; try assumption.
          * discriminate.
          * apply eq_sort_refl.
      - destruct (IH _ continued) as [[out [same [types [_ traces]]]]].
        apply sq. exists out. split; [exact same|split; [exact types|split; [congruence|exact traces]]]. }
    destruct can_continue as [[out [same [types [common traces]]]]].
    apply sq. exists ({| dname := d.(TemplateBasicAst.dname); dtype := A; dsort := s;
      dbody := tRel 0; rarg := d.(TemplateBasicAst.rarg) |} :: out).
    split; [|split].
    + constructor; [|exact same].
      apply box. split; [reflexivity|]. split; [symmetry; exact erased|reflexivity].
    + constructor; [exact (recovered_assumption sortedA relevance)|exact types].
    + split.
      * intros enabled. destruct (common enabled) as [r [a [reference' [read [eq sorts]]]]].
        exists r. split; [exact reference'|]. constructor; [now exists a|exact sorts].
      * constructor; [|exact traces]. now eapply AD.sorting.
Qed.

Local Lemma check_recursive_bodies_traced Γ Ξ original signatures bodies
    (wfΞ : wf_local Σ (Γ ,,, Ξ))
    (same : All_Forall.All2 direct_recursive_signature (map adapt original) signatures)
    (types : All_Forall.All (on_def_type (lift_typing1 (typing Σ)) Γ) signatures)
    (traces : All_Forall.All2 (signature_reconstruction Γ) original signatures)
    (correct : Forall2 (fun d body => traced (Γ ,,, Ξ)
      d.(TemplateBasicAst.dbody) (view d.(TemplateBasicAst.dbody)) body) original bodies) :
  LN.check_recursive_bodies declarations universes unfolds
    valid_sort valid_instance (encoded_context (Γ ,,, Ξ)) (length Γ) (length Ξ)
    (LN.read_signatures Γ (map adapt original)) bodies ↦ Some tt ->
  ∥ { out : mfixpoint &
      (map template_erased_definition out = map adapt original) ×
      All_Forall.All2 recursive_signature signatures out ×
      All_Forall.All (on_def_type (lift_typing1 (typing Σ)) Γ) out ×
      All_Forall.All (on_def_body (lift_typing1 (typing Σ)) Ξ Γ) out ×
      reconstructs (ej_mfix Γ Ξ original out) } ∥.
Proof.
  revert signatures types same traces.
  induction correct as [|raw inferred defs bodies source correct IH];
    intros signatures types same traces checked.
  - destruct signatures; [|inversion same].
    apply sq. exists []. repeat split; constructor.
  - inversion same as [|? declared ? rest signature same_rest]; subst.
    inversion types as [|? ? declared_type rest_types]; subst.
    inversion traces as [|? ? ? ? declared_trace rest_traces]; subst.
    destruct (unbox signature) as [names [erased argument]].
    cbn [LN.read_signatures map LN.check_recursive_bodies] in checked.
    destruct (LN.bind_some_observation _ _ _ checked) as [[] [head_checked tail_checked]].
    pose proof (sorted := recursive_lifted_type wfΣ wfΞ declared_type).
    assert (expected :
      K.weaken (length Γ) (length Ξ)
        (K.read (length (trans_local Γ)) (view raw.(TemplateBasicAst.dtype))) =
      quoted (Γ ,,, Ξ) (lift0 (length Ξ) declared.(dtype))).
    { change (view raw.(TemplateBasicAst.dtype) = trans declared.(dtype)) in erased.
      rewrite erased, !trans_local_length, K.weaken_read_encoded, trans_lift.
      unfold app_context. now rewrite length_app. }
    change (LN.check declarations universes unfolds valid_sort valid_instance (encoded_context (Γ ,,, Ξ)) inferred
      (K.weaken (length Γ) (length Ξ)
        (K.read (length (trans_local Γ)) (view raw.(TemplateBasicAst.dtype)))) ↦ Some tt) in head_checked.
    rewrite expected in head_checked.
    destruct (HT.check_with_trace_sound wfΣ hInj hHeads hNorm hComparison declarations translated unfolds unfolds_valid
      valid_sort valid_instance valid_instance_spec valid_sort_spec _ _ _ _ _ _
      source sorted head_checked) as [[b [typed [erased_body traced_body]]]].
    destruct (IH _ rest_types same_rest rest_traces tail_checked)
      as [[out [erased_out [out_signatures [out_types [out_bodies trace_tail]]]]]].
    apply sq. exists ({| dname := declared.(dname); dtype := declared.(dtype);
      dsort := declared.(dsort); dbody := b; rarg := declared.(rarg) |} :: out).
    split.
    + cbn [map]. rewrite erased_out.
      f_equal. unfold template_erased_definition. destruct raw; cbn in *.
      now rewrite <- names, <- erased, <- argument, erased_body.
    + split; [constructor; [repeat split; reflexivity|exact out_signatures]|].
      split; [now constructor|]. split.
      * constructor; [|exact out_bodies].
        exact (recovered_body sorted (recursive_declaration_relevance declared_type) typed).
      * apply AD.block_cons; try assumption.
Qed.

Lemma infer_recursive_source_traced
    (guard : LN.recursive_guard) (guard_valid : @DR.guard_spec cf gc Σ declarations (completed_direct_signatures declarations) valid_instance guard)
    Γ (wfΓ : wf_local Σ Γ) (is_cofix : bool) original index types
    (view_alignment : forall out,
      All_Forall.All (on_def_type (lift_typing1 (typing Σ)) Γ) out ->
      All_Forall.All (on_def_body (lift_typing1 (typing Σ)) (fix_context out) Γ) out ->
      map adapt original = map template_erased_definition out ->
      map (TemplateBasicAst.map_def (direct_cast_view declarations valid_instance)
        (direct_cast_view declarations valid_instance)) original = map template_erased_definition out)
    (bodies : K.context -> list (partial (option K.term))) :
  Forall2 (fun d inferred => recursive_signature_inference_traced Γ (adapt d) d
    (negb (is_cofix || use_cumulativity)) inferred) original types ->
  (forall Ξ, wf_local Σ (Γ ,,, Ξ) -> length Ξ = length original ->
    Forall2 (fun d inferred => traced (Γ ,,, Ξ) d.(TemplateBasicAst.dbody)
      (view d.(TemplateBasicAst.dbody)) inferred)
      original (bodies (encoded_context (Γ ,,, Ξ)))) ->
  traced Γ (if is_cofix then Ast.tCoFix original index else Ast.tFix original index)
    (if is_cofix then Ast.tCoFix (map adapt original) index else Ast.tFix (map adapt original) index)
    (LN.infer_recursive declarations universes unfolds valid_sort valid_instance guard (encoded_context Γ) is_cofix
      (LN.read_signatures Γ (map adapt original)) original index types
      (bodies (K.recursive_context (encoded_context Γ) (LN.read_signatures Γ (map adapt original))))).
Proof.
  intros typed_signatures typed_bodies result observed.
  unfold LN.infer_recursive in observed.
  destruct (LN.bind_some_observation _ _ _ observed) as [[] [sorted continued]].
  change (template_use_cumulativity universes) with (@use_cumulativity cf) in sorted.
  destruct (check_recursive_types_traced _ _ _ _ _ typed_signatures sorted)
    as [[defs [same [def_types [result_sorts type_traces]]]]].
  pose proof (wfΞ := recursive_context_certificate wfΣ Γ defs def_types wfΓ).
  assert (rec_context : K.recursive_context (encoded_context Γ)
    (LN.read_signatures Γ (map adapt original)) =
    encoded_context (Γ ,,, fix_context defs)).
  { unfold LN.read_signatures, encoded_context.
    rewrite K.recursive_context_read, (direct_recursive_context _ _ same).
    unfold trans_local, app_context. now rewrite map_app. }
  assert (len : length original = length (fix_context defs)).
  { unfold fix_context. rewrite length_rev, MRList.mapi_length.
    apply All_Forall.All2_length in same. now rewrite length_map in same. }
  rewrite rec_context, K.read_context_length, trans_local_length in continued.
  unfold LN.read_signatures at 1 in continued. rewrite !length_map, len in continued.
  destruct (LN.bind_some_observation _ _ _ continued) as [[] [checked returned]].
  destruct (check_recursive_bodies_traced _ _ _ _ _ wfΞ same def_types type_traces
    (typed_bodies _ wfΞ (eq_sym len)) checked)
    as [[out [erased [out_sig [out_types [out_bodies trace]]]]]].
  assert (body_types : All_Forall.All (on_def_body (lift_typing1 (typing Σ)) (fix_context out) Γ) out).
  { now rewrite <- (recursive_signature_context _ _ out_sig). }
  pose proof (recursive_signature_context _ _ out_sig) as context_eq.
  rewrite context_eq in trace.
  unfold LN.finish_recursive in returned.
  rewrite K.close_read_context in returned.
  destruct (guard is_cofix (trans_local Γ) original) eqn:accepted;
    [|apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned; discriminate].
  rewrite <- erased in returned.
  pose proof (valid := guard_valid is_cofix Γ original out I wfΓ out_types body_types
    trace (view_alignment _ out_types body_types (eq_sym erased)) accepted).
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
  unfold LN.read_signatures in returned. rewrite !nth_error_map in returned.
  destruct (nth_error out index) as [d|] eqn:selected; [|discriminate].
  cbn in returned. injection returned as <-.
  rewrite <- erased. destruct is_cofix; cbn in valid;
    [destruct valid as [guarded wellformed]|destruct valid as [guarded [wellformed [obligations]]]];
    apply sq.
  - assert (typed : Σ ⨾ Γ ⊢ tCoFix out index : d.(dtype)).
    { eapply type_CoFix; first [eassumption|eauto]. }
    exists (tCoFix out index), d.(dtype). split; [exact typed|].
    split; [reflexivity|]. split; [reflexivity|]. now eapply (AD.recursive valid_instance Γ true).
  - assert (wellformed' : wf_fixpoint_typing Σ out).
    { split; [exact wellformed|]. intros disabled.
      assert (enabled : negb (false || use_cumulativity) = true) by now rewrite disabled.
      destruct (result_sorts enabled) as [s [_ sorts]].
      eapply recursive_signature_result_sort; [exact out_sig|now exists s]. }
    assert (typed : Σ ⨾ Γ ⊢ tFix out index : d.(dtype)).
    { eapply type_Fix; first [eassumption|eauto]. }
    exists (tFix out index), d.(dtype). split; [exact typed|].
    split; [reflexivity|]. split; [reflexivity|]. now eapply (AD.recursive valid_instance Γ false).
Qed.

End AlgorithmView.

Lemma infer_at_recursive_signature_traced Γ d is_cofix
    ordinary infer read with_casts depth raw :
  traced Γ d.(TemplateBasicAst.dtype) d.(TemplateBasicAst.dtype) (ordinary tt) ->
  (is_cofix = false -> use_cumulativity = false ->
    signature_inference_traced Γ d.(TemplateBasicAst.dtype) d.(TemplateBasicAst.dtype) d.(TemplateBasicAst.rarg)
      (LN.infer_signature declarations universes unfolds valid_sort valid_instance infer read with_casts
        depth raw (encoded_context Γ) d.(TemplateBasicAst.rarg))) ->
  recursive_signature_inference_traced Γ d d (negb (is_cofix || use_cumulativity))
    (LN.infer_recursive_signature declarations universes unfolds valid_sort valid_instance
      is_cofix ordinary infer read with_casts depth raw (encoded_context Γ) d.(TemplateBasicAst.rarg)).
Proof. apply infer_recursive_signature_traced. Qed.

Lemma infer_at_recursive_traced
    (guard : LN.recursive_guard)
    (guard_valid : @DR.guard_spec cf gc Σ declarations (completed_direct_signatures declarations) valid_instance guard)
    Γ (wfΓ : wf_local Σ Γ) (is_cofix : bool) original index types
    (bodies : K.context -> list (partial (option K.term))) :
  Forall2 (fun d inferred => recursive_signature_inference_traced Γ d d
    (negb (is_cofix || use_cumulativity)) inferred) original types ->
  (forall Ξ, wf_local Σ (Γ ,,, Ξ) -> length Ξ = length original ->
    Forall2 (fun d inferred => traced (Γ ,,, Ξ) d.(TemplateBasicAst.dbody)
      d.(TemplateBasicAst.dbody) inferred)
      original (bodies (encoded_context (Γ ,,, Ξ)))) ->
  traced Γ (if is_cofix then Ast.tCoFix original index else Ast.tFix original index)
    (if is_cofix then Ast.tCoFix original index else Ast.tFix original index)
    (LN.infer_recursive declarations universes unfolds valid_sort valid_instance guard (encoded_context Γ) is_cofix
      (LN.read_signatures Γ original) original index types
      (bodies (K.recursive_context (encoded_context Γ) (LN.read_signatures Γ original)))).
Proof.
  intros signature_traces body_traces.
  assert (view_id : map (TemplateBasicAst.map_def (fun t => t) (fun t => t)) original = original).
  { clear signature_traces body_traces. induction original as [|[name dtype body rarg] defs IH]; cbn; [reflexivity|now rewrite IH]. }
  assert (aligned : forall out,
      All_Forall.All (on_def_type (lift_typing1 (typing Σ)) Γ) out ->
      All_Forall.All (on_def_body (lift_typing1 (typing Σ)) (fix_context out) Γ) out ->
      map (TemplateBasicAst.map_def (fun t => t) (fun t => t)) original = map template_erased_definition out ->
      map (TemplateBasicAst.map_def (direct_cast_view declarations valid_instance)
        (direct_cast_view declarations valid_instance)) original = map template_erased_definition out).
  {
    intros out types_ok bodies_ok erased.
    rewrite view_id in erased. rewrite erased.
    eapply (direct_cast_view_definitions_of_typed
      (completed_direct_environment_contract wfΣ declarations translated) valid_instance hInj hHeads hNorm);
      eassumption.
  }
  pose proof (infer_recursive_source_traced (fun t => t) guard guard_valid Γ wfΓ is_cofix
    original index types aligned bodies signature_traces body_traces) as sound.
  now rewrite view_id in sound.
Qed.

End RecursiveTrace.
