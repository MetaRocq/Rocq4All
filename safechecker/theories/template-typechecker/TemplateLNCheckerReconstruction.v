(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List PeanoNat Lia.
From MetaRocq.Common Require Import BasicAst Universes config.
From MetaRocq.Utils Require Import MRSquash.
From MetaRocq.Template Require Import TemplateSyntaxSharing.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.Export Require TemplateContract.
From MetaRocq.PCUIC Require Import PCUICConversionBoundary PCUICAst PCUICTyping
  PCUICGuardSpecification PCUICCumulativitySpec PCUICPrimitive PCUICPrimitiveFree
  PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateBidirectional
  TemplateDirectCheckApplication TemplateDirectCheckEliminations TemplateDirectConversionModel
  TemplateConversionLazyDeltaCorrectness.
From MetaRocq.SafeChecker Require TemplateLNReferenceLeaves TemplateLNKernelReadback
  TemplateLNKernelTyping TemplateAnnotationDerivation TemplateLNHeadTrace
  TemplateLNRecursiveTrace TemplateDirectReconstruction.
From Partial Require Import Util Partial.
Import ListNotations.
Import TemplateLazyDeltaCorrectness.

Module LN := TemplateLNKernelTyping.TemplateLNKernelTyping.
Module R := TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.
Module K := TemplateLNKernelReadback.TemplateLNKernelReadback.
Module AD := TemplateAnnotationDerivation.
Module HT := TemplateLNHeadTrace.
Module Rec := TemplateLNRecursiveTrace.
Module DR := TemplateDirectReconstruction.DirectReconstruction.

Local Open Scope type_scope.
Section CheckerSoundness.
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



Context (guard : LN.recursive_guard)
  (exposed_head : HT.head_with_reduction (Σ := Σ) declarations unfolds).


Local Abbreviation reconstructs vi :=
  (@AD.annotation_derivation cf gc Σ declarations (completed_direct_signatures declarations) vi).
Local Abbreviation check_judgment := TemplateBidirectional.ej_check.

Local Lemma infer_at_spine_traced_sound valid_instance
    (valid_instance_spec : forall u i,
       valid_instance u i = true <-> consistent_instance_ext Σ u i) valid_sort
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ f a rest inputs inferred :
  wf_local Σ Γ ->
  LN.traced_inference (Σ := Σ) declarations valid_instance Γ f f inferred ->
  Forall2 (fun r '(encoded, run) =>
    encoded = K.read (length (trans_local Γ)) r /\
    LN.traced_inference (Σ := Σ) declarations valid_instance Γ r r run) (a :: rest) inputs ->
  LN.traced_inference (Σ := Σ) declarations valid_instance Γ (Ast.tApp f (a :: rest))
    (Ast.tApp f (a :: rest))
    (LN.infer_spine declarations universes unfolds valid_sort valid_instance (encoded_context Γ)
      (K.syntax (K.read (length (trans_local Γ)) f)) inputs inferred).
Proof.
  intros wfΓ fun_sound args_sound.
  set (pairs := map (fun r => (r, r)) (a :: rest)).
  assert (fst_pairs : map fst pairs = a :: rest).
  { unfold pairs. rewrite map_map. apply List.map_id. }
  assert (snd_pairs : map snd pairs = a :: rest).
  { unfold pairs. rewrite map_map. apply List.map_id. }
  assert (aligned : Forall2 (HT.aligned_spine_argument
    (Σ := Σ) declarations (signatures := completed_direct_signatures declarations)
    valid_instance Γ) pairs inputs).
  { unfold pairs. generalize dependent inputs. clear fst_pairs snd_pairs pairs.
    generalize (a :: rest) as raws.
    intros raws values args. induction args as [|r [encoded run] rs runs [read_input input_sound] _ IH].
    - constructor.
    - constructor; [split; assumption|exact IH]. }
  assert (ordinary : LN.traced_inference (Σ := Σ) declarations valid_instance Γ
    (Ast.mkApps f (a :: rest)) (Ast.mkApps f (a :: rest))
    (LN.apply_spine declarations universes unfolds (encoded_context Γ)
      (LN.check declarations universes unfolds valid_sort valid_instance (encoded_context Γ))
      inputs inferred)).
  { rewrite <- fst_pairs at 1. rewrite <- snd_pairs at 1.
    eapply HT.apply_spine_with_trace_sound; try eassumption. }
  assert (checked_arguments : Forall2 (LN.checked_argument_with_trace (Σ := Σ) declarations unfolds valid_sort valid_instance Γ
    (fun raw => raw) (fun r t T => reconstructs valid_instance (check_judgment Γ r t T)))
    (a :: rest) inputs).
  { revert args_sound. clear ordinary aligned.
    generalize (a :: rest) as raws. clear fst_pairs snd_pairs pairs.
    intros raws args. induction args as [|r [encoded run] rs runs [read_input input_sound] _ IH].
    - constructor.
    - constructor; [|exact IH]. split; [exact read_input|].
      intros A s sorted checked.
      exact (LN.traced_check_sound wfΣ hInj hHeads hNorm hComparison declarations translated unfolds unfolds_valid _ _ valid_instance_spec valid_sort_spec _ _ _ _ _ _
        input_sound sorted checked). }
  destruct f; cbn [K.read K.read_at K.syntax K.map_free_shared syntax_equal
    K.map_free K.map_free_step LN.infer_spine]; try exact ordinary.
  - intros result observed.
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed. discriminate.
  - replace (Ast.tApp (Ast.tInd ind u) (a :: rest)) with
      (Ast.mkApps (Ast.tInd ind u) (map id (a :: rest))) at 2 by now rewrite List.map_id.
    eapply (LN.global_inference_to_traced declarations valid_instance Γ (Ast.tInd ind u) id (a :: rest)).
    eapply LN.infer_inductive_sound_with_trace; eassumption.
  - replace (Ast.tApp (Ast.tConstruct ind idx u) (a :: rest)) with
      (Ast.mkApps (Ast.tConstruct ind idx u) (map id (a :: rest))) at 2 by now rewrite List.map_id.
    eapply (LN.global_inference_to_traced declarations valid_instance Γ (Ast.tConstruct ind idx u) id (a :: rest)).
    eapply LN.infer_constructor_sound_with_trace; eassumption.
Qed.

Context
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (valid_instance_spec : forall u i,
    valid_instance u i = true <-> consistent_instance_ext Σ u i)
  (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
  (guard_sound : @DR.guard_spec cf gc Σ declarations (completed_direct_signatures declarations)
    valid_instance guard).

Theorem infer_at_traced :
  forall raw Γ (size depth : nat),
  (depth + size)%nat = length (trans_local Γ) ->
  wf_local Σ Γ ->
  LN.traced_inference (Σ := Σ) declarations valid_instance Γ raw raw (LN.infer_at declarations universes unfolds valid_sort valid_instance guard size depth
    (K.syntax (K.read_at size depth raw)) (encoded_context Γ)).
Proof.
  fix IH 1. intros raw Γ size depth lengths wfΓ.
  destruct raw as [i|name|key args|s|t kind A|na A B|na A b|na b A t|f args
    |kn u|ind u|ind n u|ci p c branches|p c|defs n|defs n|w|x|str|u values default A|ind n|names payload expansion];
    try solve [apply LN.infer_at_relative_traced_sound; assumption];
    cbn [K.read_at K.syntax K.map_free_shared syntax_equal K.map_free K.map_free_step LN.infer_at];
    try solve [intros result returned;
      apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned; discriminate].
  - now apply LN.infer_universe_traced_sound.
  - apply (LN.infer_product_traced_sound wfΣ hInj hHeads hNorm hComparison declarations translated unfolds).
    + now apply IH.
    + intros sa X sb sorted erasure relevance body.
      change (LN.infer_sort declarations universes unfolds
        (LN.extend (encoded_context Γ) na None (K.open_binders size depth (K.read_at size depth A)))
        (LN.infer_at declarations universes unfolds valid_sort valid_instance guard size (S depth)
          (K.syntax (K.read_at size (S depth) B))
          (LN.extend (encoded_context Γ) na None (K.open_binders size depth (K.read_at size depth A))))
        ↦ Some sb) in body.
      rewrite <- erasure, LN.opened_assumption with (s := sa) in body by exact lengths.
      eapply (LN.traced_sort_sound wfΣ hInj hHeads hNorm hComparison declarations translated unfolds); [|exact body].
      apply IH.
      * now cbn [Nat.add trans_local map length]; rewrite lengths.
      * apply All_local_env_snoc; [exact wfΓ|].
        exact (tt, (sa; (sorted, box (conj eq_refl relevance)))).
  - change (LN.traced_inference (Σ := Σ) declarations valid_instance Γ (Ast.tLambda na A b) (Ast.tLambda na A b)
      (LN.infer_lambda declarations universes unfolds (encoded_context Γ) na
        (K.open_binders size depth (K.read_at size depth A))
        (LN.infer_at declarations universes unfolds valid_sort valid_instance guard size depth
          (K.syntax (K.read_at size depth A)) (encoded_context Γ))
        (fun _ => LN.infer_at declarations universes unfolds valid_sort valid_instance guard size (S depth)
          (K.syntax (K.read_at size (S depth) b))
          (LN.extend (encoded_context Γ) na None (K.open_binders size depth (K.read_at size depth A)))))).
    rewrite (K.open_binders_read size depth A), lengths.
    apply (LN.infer_lambda_traced_sound wfΣ hInj hHeads hNorm hComparison declarations translated unfolds); [now apply IH|].
    intros sa X sorted erasure relevance.
    rewrite <- erasure.
    change (LN.traced_inference (Σ := Σ) declarations valid_instance (vass na sa X :: Γ) b b
      (LN.infer_at declarations universes unfolds valid_sort valid_instance guard size (S depth)
        (K.syntax (K.read_at size (S depth) b)) (encoded_context (vass na sa X :: Γ)))).
    apply IH.
    + now cbn [Nat.add trans_local map length]; rewrite lengths.
    + apply All_local_env_snoc; [exact wfΓ|].
      exact (tt, (sa; (sorted, box (conj eq_refl relevance)))).
  - change (LN.traced_inference (Σ := Σ) declarations valid_instance Γ (Ast.tLetIn na b A t) (Ast.tLetIn na b A t)
      (LN.infer_let declarations universes unfolds valid_sort valid_instance (encoded_context Γ) na
        (K.open_binders size depth (K.read_at size depth A))
        (K.open_binders size depth (K.read_at size depth b))
        (LN.infer_at declarations universes unfolds valid_sort valid_instance guard size depth
          (K.syntax (K.read_at size depth A)) (encoded_context Γ))
        (LN.infer_at declarations universes unfolds valid_sort valid_instance guard size depth
          (K.syntax (K.read_at size depth b)) (encoded_context Γ))
        (fun _ => LN.infer_at declarations universes unfolds valid_sort valid_instance guard size (S depth)
          (K.syntax (K.read_at size (S depth) t))
          (LN.extend (encoded_context Γ) na
            (Some (K.open_binders size depth (K.read_at size depth b)))
            (K.open_binders size depth (K.read_at size depth A)))))).
    rewrite (K.open_binders_read size depth A), (K.open_binders_read size depth b), lengths.
    apply (LN.infer_let_traced_sound wfΣ hInj hHeads hNorm hComparison declarations translated unfolds unfolds_valid _ _ valid_instance_spec valid_sort_spec); [now apply IH|now apply IH|].
    intros sa X v sorted erasure typed erased relevance.
    rewrite <- erasure, <- erased.
    change (LN.traced_inference (Σ := Σ) declarations valid_instance (vdef na sa v X :: Γ) t t
      (LN.infer_at declarations universes unfolds valid_sort valid_instance guard size (S depth)
        (K.syntax (K.read_at size (S depth) t)) (encoded_context (vdef na sa v X :: Γ)))).
    apply IH.
    + now cbn [Nat.add trans_local map length]; rewrite lengths.
    + apply All_local_env_snoc; [exact wfΓ|].
      exact (typed, (sa; (sorted, box (conj eq_refl relevance)))).
  - destruct args as [|arg args].
    + intros result returned. apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
      discriminate.
    + cbn [map]. rewrite map_map.
      change (LN.traced_inference (Σ := Σ) declarations valid_instance Γ (Ast.tApp f (arg :: args)) (Ast.tApp f (arg :: args))
        (LN.infer_spine declarations universes unfolds valid_sort valid_instance (encoded_context Γ)
          (K.syntax (K.read_at size depth f))
          (map (fun a => (K.open_binders size depth (K.read_at size depth a),
            LN.infer_at declarations universes unfolds valid_sort valid_instance guard size depth
              (K.syntax (K.read_at size depth a)) (encoded_context Γ))) (arg :: args))
          (LN.infer_at declarations universes unfolds valid_sort valid_instance guard size depth
            (K.syntax (K.read_at size depth f)) (encoded_context Γ)))).
      assert (dispatch : forall inputs inferred,
        LN.infer_spine declarations universes unfolds valid_sort valid_instance (encoded_context Γ)
          (K.syntax (K.read_at size depth f)) inputs inferred =
        LN.infer_spine declarations universes unfolds valid_sort valid_instance (encoded_context Γ)
          (K.syntax (K.read (length (trans_local Γ)) f)) inputs inferred).
      { intros inputs inferred. destruct f; reflexivity. }
      rewrite dispatch. eapply infer_at_spine_traced_sound; [exact valid_instance_spec|exact valid_sort_spec|exact wfΓ|now apply IH|].
      induction (arg :: args) as [|a rest recursion]; cbn [map].
      * constructor.
      * constructor; [|exact recursion].
        split; [now rewrite K.open_binders_read, lengths|now apply IH].
  - now apply LN.infer_constant_traced_sound.
  - eapply (LN.global_inference_to_traced declarations valid_instance Γ (Ast.tInd ind u) (fun x => x) []).
    eapply LN.infer_inductive_sound_with_trace; first [eassumption|constructor].
  - eapply (LN.global_inference_to_traced declarations valid_instance Γ (Ast.tConstruct ind n u) (fun x => x) []).
    eapply LN.infer_constructor_sound_with_trace; first [eassumption|constructor].
  - rewrite LN.open_case_predicate_read.
    cbn [Ast.map_predicate_k Ast.pparams Ast.pinvert Ast.pcontext Ast.preturn].
    rewrite !map_map.
    cbn [Ast.map_branch Ast.bcontext Ast.bbody].
    lazymatch goal with
    | |- context [match option_map (map ?encode_arg) ?inversion with
                  | Some args => map ?callback args | None => [] end] =>
      replace (match option_map (map encode_arg) inversion with
               | Some args => map callback args | None => [] end)
        with (match inversion with
              | Some args => map (fun a => callback (encode_arg a)) args | None => [] end)
        by (destruct inversion; cbn [option_map]; [now rewrite map_map|reflexivity])
    end.
    change (LN.traced_inference (Σ := Σ) declarations valid_instance Γ (Ast.tCase ci p c branches) (Ast.tCase ci p c branches)
      (LN.infer_case declarations universes unfolds valid_sort valid_instance (encoded_context Γ) ci
        (Ast.map_predicate_k id (K.map_free (K.name_index (depth + size))) 0 p)
        (K.syntax (K.open_binders size depth (K.read_at size depth c)))
        (map (fun a => (K.open_binders size depth (K.read_at size depth a),
          LN.infer_at declarations universes unfolds valid_sort valid_instance guard size depth
            (K.syntax (K.read_at size depth a)) (encoded_context Γ))) p.(Ast.pparams))
        (match p.(Ast.pinvert) with
        | Some terms => map (fun a => (K.open_binders size depth (K.read_at size depth a),
            LN.infer_at declarations universes unfolds valid_sort valid_instance guard size depth
              (K.syntax (K.read_at size depth a)) (encoded_context Γ))) terms
        | None => []
        end)
        (fun inner => LN.infer_at declarations universes unfolds valid_sort valid_instance guard size
          (length p.(Ast.pcontext) + depth)
          (K.syntax (K.read_at size (length p.(Ast.pcontext) + depth) p.(Ast.preturn))) inner)
        (LN.infer_at declarations universes unfolds valid_sort valid_instance guard size depth
          (K.syntax (K.read_at size depth c)) (encoded_context Γ))
        (map (fun br =>
          (br.(Ast.bcontext), fun inner => LN.infer_at declarations universes unfolds valid_sort valid_instance guard size
            (length br.(Ast.bcontext) + depth)
            (K.syntax (K.read_at size (length br.(Ast.bcontext) + depth) br.(Ast.bbody))) inner)) branches))).
    rewrite K.open_binders_read, lengths.
    lazymatch goal with
    | |- LN.traced_inference _ _ _ _ _ (LN.infer_case _ _ _ _ _ _ _ _ _ _ _ _ _ (map ?callback branches)) =>
      let raw_callback := (eval cbv beta iota zeta delta [snd] in
        (fun br : Ast.branch Ast.term => (br, snd (callback br)))) in
      replace (map callback branches) with (map LN.case_input_names (map raw_callback branches))
        by (rewrite map_map; reflexivity);
      replace branches with (map fst (map raw_callback branches)) at 1 2
        by (rewrite map_map; first [apply List.map_id | symmetry; apply List.map_id])
    end.
    eapply (LN.infer_at_case_traced_sound wfΣ hInj hHeads hNorm hComparison declarations translated unfolds unfolds_valid); [exact valid_instance_spec|exact valid_sort_spec|exact wfΓ| | | |now apply IH|].
    + destruct p as [instance params names motive inversion].
      induction params as [|a rest IHrest]; cbn [Ast.pparams map]; constructor.
      * split; [now rewrite K.open_binders_read, lengths|now apply IH].
      * exact IHrest.
    + destruct p as [instance params names motive [indices|]]; cbn [Ast.pinvert];
        intros inversion selected; [injection selected as <-|discriminate].
      induction indices as [|a rest IHrest]; cbn [map]; constructor.
      * split; [now rewrite K.open_binders_read, lengths|now apply IH].
      * exact IHrest.
    + destruct p as [instance params names motive inversion].
      intros Δ wfΔ length_context. apply IH; [|exact wfΔ].
      rewrite trans_local_length. unfold app_context. rewrite length_app, length_context.
      rewrite trans_local_length in lengths. cbn [fst]. lia.
    + induction branches as [|[names body] rest IHrest]; cbn [map]; constructor; [|exact IHrest].
      intros Δ wfΔ length_context. apply IH; [|exact wfΔ].
      rewrite trans_local_length. unfold app_context. rewrite length_app, length_context.
      rewrite trans_local_length in lengths. cbn [fst]. lia.
  - change (LN.traced_inference (Σ := Σ) declarations valid_instance Γ (Ast.tProj p c) (Ast.tProj p c)
      (LN.infer_projection declarations universes unfolds (encoded_context Γ) p
        (K.open_binders size depth (K.read_at size depth c))
        (LN.infer_at declarations universes unfolds valid_sort valid_instance guard size depth
          (K.syntax (K.read_at size depth c)) (encoded_context Γ)))).
    rewrite K.open_binders_read, lengths.
    eapply HT.infer_projection_with_trace_sound; try eassumption. now apply IH.
  - cbn [K.map_free K.map_free_step] in *.
    rewrite (LN.opened_recursive_read Γ size depth defs lengths), LN.guard_definitions_read, !map_map, length_map.
    change (LN.traced_inference (Σ := Σ) declarations valid_instance Γ (if false then Ast.tCoFix defs n else Ast.tFix defs n) (if false then Ast.tCoFix defs n else Ast.tFix defs n)
      (LN.infer_recursive declarations universes unfolds valid_sort valid_instance guard (encoded_context Γ) false
        (LN.read_signatures Γ defs) defs n
        (map (fun d => LN.infer_recursive_signature declarations universes unfolds valid_sort valid_instance false
          (fun _ => LN.infer_at declarations universes unfolds valid_sort valid_instance guard size depth
            (K.syntax (K.read_at size depth d.(TemplateBasicAst.dtype))) (encoded_context Γ))
          (LN.infer_at declarations universes unfolds valid_sort valid_instance guard size)
          (fun k _ t => K.open_binders size k (K.encode t))
          false depth (K.syntax (K.read_at size depth d.(TemplateBasicAst.dtype)))
          (encoded_context Γ) d.(TemplateBasicAst.rarg)) defs)
        ((fun locals => map (fun d =>
          LN.infer_at declarations universes unfolds valid_sort valid_instance guard size (length defs + depth)
            (K.syntax (K.read_at size (length defs + depth) d.(TemplateBasicAst.dbody))) locals)
          defs) (K.recursive_context (encoded_context Γ) (LN.read_signatures Γ defs))))).
    apply (Rec.infer_at_recursive_traced wfΣ hInj hHeads hNorm hComparison declarations translated unfolds unfolds_valid valid_sort valid_instance valid_instance_spec valid_sort_spec guard guard_sound Γ wfΓ false).
    + induction defs as [|d rest IHrest]; cbn [map]; constructor; [|exact IHrest].
      apply Rec.infer_at_recursive_signature_traced; [now apply IH|].
      intros _ disabled.
      assert (extend_length : forall (k : nat) Ξ (decl : context_decl),
          (k + size)%nat = length (trans_local Ξ) ->
          (S k + size)%nat = length (trans_local (decl :: Ξ))).
      { intros k Ξ decl len.
        change (S (k + size) = S (length (trans_local Ξ))). now rewrite len. }
      eapply (Rec.infer_signature_traced wfΣ hInj hHeads hNorm hComparison declarations translated unfolds unfolds_valid valid_sort valid_instance valid_instance_spec valid_sort_spec disabled
        (fun k Ξ => (k + size)%nat = length (trans_local Ξ)) extend_length (fun t => t)
        (fun k t => K.syntax (K.read_at size k t))); try exact lengths; try exact wfΓ.
      * intros k Ξ t len.
        change (K.open_binders size k (K.read_at size k t) = K.read (length (trans_local Ξ)) t).
        now rewrite K.open_binders_read, len.
      * reflexivity.
      * reflexivity.
      * reflexivity.
      * intros k t ok. now destruct t.
      * reflexivity.
      * reflexivity.
      * discriminate.
      * discriminate.
      * refine ((fix subterms (t : Ast.term) :
          Rec.signature_subterms_traced (Σ := Σ) declarations valid_instance (fun k Ξ => (k + size)%nat = length (trans_local Ξ))
            (fun t => t) (fun k t => K.syntax (K.read_at size k t))
            (LN.infer_at declarations universes unfolds valid_sort valid_instance guard size) t
          := _) d.(TemplateBasicAst.dtype)).
        destruct t; cbn [Rec.signature_subterms_traced]; try exact I.
        -- split; [intros Ξ k aligned local; now apply IH|apply subterms].
        -- split; [intros Ξ k aligned local; now apply IH|].
           split; [intros Ξ k aligned local; now apply IH|apply subterms].
        -- split; [intros Ξ k aligned local; now apply IH|].
           split; [intros Ξ k aligned local; now apply IH|apply subterms].
    + intros Ξ wfΞ align.
      remember (length defs) as block_size in *.
      assert (inner_lengths : (block_size + depth + size)%nat = length (trans_local (Γ ,,, Ξ))).
      { rewrite !trans_local_length in lengths |- *.
         unfold app_context. rewrite length_app. lia. }
      clear align Heqblock_size.
      induction defs as [|d rest IHrest]; cbn [map]; constructor.
      * apply IH; [exact inner_lengths|exact wfΞ].
      * exact IHrest.
  - cbn [K.map_free K.map_free_step] in *.
    rewrite (LN.opened_recursive_read Γ size depth defs lengths), LN.guard_definitions_read, !map_map, length_map.
    change (LN.traced_inference (Σ := Σ) declarations valid_instance Γ (if true then Ast.tCoFix defs n else Ast.tFix defs n) (if true then Ast.tCoFix defs n else Ast.tFix defs n)
      (LN.infer_recursive declarations universes unfolds valid_sort valid_instance guard (encoded_context Γ) true
        (LN.read_signatures Γ defs) defs n
        (map (fun d => LN.infer_recursive_signature declarations universes unfolds valid_sort valid_instance true
          (fun _ => LN.infer_at declarations universes unfolds valid_sort valid_instance guard size depth
            (K.syntax (K.read_at size depth d.(TemplateBasicAst.dtype))) (encoded_context Γ))
          (LN.infer_at declarations universes unfolds valid_sort valid_instance guard size)
          (fun k _ t => K.open_binders size k (K.encode t))
          false depth (K.syntax (K.read_at size depth d.(TemplateBasicAst.dtype)))
          (encoded_context Γ) d.(TemplateBasicAst.rarg)) defs)
        ((fun locals => map (fun d =>
          LN.infer_at declarations universes unfolds valid_sort valid_instance guard size (length defs + depth)
            (K.syntax (K.read_at size (length defs + depth) d.(TemplateBasicAst.dbody))) locals)
          defs) (K.recursive_context (encoded_context Γ) (LN.read_signatures Γ defs))))).
    apply (Rec.infer_at_recursive_traced wfΣ hInj hHeads hNorm hComparison declarations translated unfolds unfolds_valid valid_sort valid_instance valid_instance_spec valid_sort_spec guard guard_sound Γ wfΓ true).
    + induction defs as [|d rest IHrest]; cbn [map]; constructor; [|exact IHrest].
      apply Rec.infer_at_recursive_signature_traced; [now apply IH|].
      discriminate.
    + intros Ξ wfΞ align.
      remember (length defs) as block_size in *.
      assert (inner_lengths : (block_size + depth + size)%nat = length (trans_local (Γ ,,, Ξ))).
      { rewrite !trans_local_length in lengths |- *.
         unfold app_context. rewrite length_app. lia. }
      clear align Heqblock_size.
      induction defs as [|d rest IHrest]; cbn [map]; constructor.
      * apply IH; [exact inner_lengths|exact wfΞ].
      * exact IHrest.
  - exact (LN.infer_scalar_traced_sound wfΣ declarations translated valid_instance Γ wfΓ (prim_int w) I).
  - exact (LN.infer_scalar_traced_sound wfΣ declarations translated valid_instance Γ wfΓ (prim_float x) I).
  - exact (LN.infer_scalar_traced_sound wfΣ declarations translated valid_instance Γ wfΓ (prim_string str) I).
  - cbn [K.map_free K.map_free_step] in *.
    rewrite map_map.
    change (LN.traced_inference (Σ := Σ) declarations valid_instance Γ (Ast.tArray u values default A) (Ast.tArray u values default A)
      (LN.infer_array declarations universes unfolds valid_sort valid_instance (encoded_context Γ) u
        (K.open_binders size depth (K.read_at size depth A))
        (LN.infer_at declarations universes unfolds valid_sort valid_instance guard size depth
          (K.syntax (K.read_at size depth A)) (encoded_context Γ))
        (LN.infer_at declarations universes unfolds valid_sort valid_instance guard size depth
          (K.syntax (K.read_at size depth default)) (encoded_context Γ))
        (map (fun value => LN.infer_at declarations universes unfolds valid_sort valid_instance guard
          size depth (K.syntax (K.read_at size depth value)) (encoded_context Γ)) values))).
    rewrite K.open_binders_read, lengths.
    pose (aligned := map (fun t => (t, t)) values).
    assert (fst_eq : map fst aligned = values) by (unfold aligned; rewrite map_map; apply List.map_id).
    assert (snd_eq : map snd aligned = values) by (unfold aligned; rewrite map_map; apply List.map_id).
    replace (Ast.tArray u values default A) with
      (Ast.tArray u (map fst aligned) default A) at 1 by now rewrite fst_eq.
    replace (Ast.tArray u values default A) with
      (Ast.tArray u (map snd aligned) default A) at 1 by now rewrite snd_eq.
    eapply (LN.infer_array_traced wfΣ hInj hHeads hNorm hComparison declarations translated unfolds unfolds_valid _ valid_sort_spec _ valid_instance_spec); try assumption; try now apply IH.
    unfold aligned. clear fst_eq snd_eq aligned. induction values as [|value rest rest_IH].
    + apply Forall2_nil.
    + constructor; [now apply IH|exact rest_IH].
  - now apply LN.infer_nat_traced_sound.
  - change (LN.traced_inference (Σ := Σ) declarations valid_instance Γ (Ast.tStr names payload expansion) (Ast.tStr names payload expansion)
      (LN.infer_string declarations universes unfolds valid_sort valid_instance (encoded_context Γ)
        names payload (K.open_binders size depth (K.read_at size depth expansion))
        (LN.infer_at declarations universes unfolds valid_sort valid_instance guard size depth
          (K.syntax (K.read_at size depth expansion)) (encoded_context Γ)))).
    rewrite K.open_binders_read, lengths.
    apply (LN.infer_string_traced wfΣ hInj hHeads hNorm hComparison declarations translated unfolds unfolds_valid); [exact valid_instance_spec|exact valid_sort_spec|exact wfΓ|now apply IH].
Qed.

Local Lemma infer_encoded_traced Γ raw :
  wf_local Σ Γ ->
  LN.traced_inference (cf := cf) (gc := gc) (Σ := Σ) declarations valid_instance Γ raw raw
    (LN.infer_with_policy declarations universes unfolds valid_sort valid_instance guard
      (encoded_context Γ) (K.read (length (trans_local Γ)) raw)).
Proof.
  intros wfΓ. rewrite LN.infer_with_policy_exact, K.read_context_length.
  apply infer_at_traced; [reflexivity|exact wfΓ].
Qed.

Local Lemma infer_casts_traced :
  let view := direct_cast_view declarations valid_instance in
  forall raw Γ, wf_local Σ Γ ->
  LN.traced_inference (cf := cf) (gc := gc) (Σ := Σ) declarations valid_instance Γ raw (view raw)
    (LN.infer_casts declarations universes unfolds valid_sort valid_instance guard (encoded_context Γ) raw).
Proof.
  cbv zeta. fix IH 1. intros raw Γ wfΓ.
  destruct raw as [i|id|key subs|s|subject kind target|na A B|na A b|na b A t|f args
    |c u|ind u|ind n u|ci pred receiver branches|p receiver|defs n|defs n|w|x|str|u values default A|ind n|names payload expansion];
    cbn [LN.infer_casts];
    try solve [
      lazymatch goal with
      | |- context [if TemplateContract.cast_free ?raw then _ else _] =>
        destruct (TemplateContract.cast_free raw) eqn:free;
        [rewrite K.read_context_length;
         change (direct_cast_view declarations valid_instance raw) with raw;
         eapply infer_encoded_traced; eassumption
        |intros result declined;
         apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in declined; discriminate]
      end
    ].
  - cbn [direct_cast_view].
    eapply (LN.infer_cast_traced_sound wfΣ hInj hHeads hNorm hComparison declarations translated unfolds unfolds_valid valid_sort valid_instance); [exact valid_instance_spec|exact valid_sort_spec|now apply IH|now apply IH].
  - cbn [direct_cast_view].
    apply (LN.infer_product_traced_sound wfΣ hInj hHeads hNorm hComparison declarations translated unfolds valid_instance); [now apply IH|].
    intros sa X sb sorted erasure relevance body.
    rewrite K.read_context_length, <- erasure in body.
    change (LN.infer_sort declarations universes unfolds (encoded_context (vass na sa X :: Γ))
      (LN.infer_casts declarations universes unfolds valid_sort valid_instance guard
        (encoded_context (vass na sa X :: Γ)) B) ↦ Some sb) in body.
    eapply (LN.traced_sort_sound wfΣ hInj hHeads hNorm hComparison declarations translated unfolds valid_instance); [|exact body].
    apply IH, All_local_env_snoc; [exact wfΓ|].
    exact (tt, (sa; (sorted, box (conj eq_refl relevance)))).
  - cbn [direct_cast_view].
    rewrite K.read_context_length.
    apply (LN.infer_lambda_traced_sound wfΣ hInj hHeads hNorm hComparison declarations translated unfolds valid_instance); [now apply IH|].
    intros sa X sorted erasure relevance.
    rewrite <- erasure.
    change (LN.traced_inference (cf := cf) (gc := gc) (Σ := Σ) declarations valid_instance (vass na sa X :: Γ) b (direct_cast_view declarations valid_instance b)
      (LN.infer_casts declarations universes unfolds valid_sort valid_instance guard
        (encoded_context (vass na sa X :: Γ)) b)).
    apply IH, All_local_env_snoc; [exact wfΓ|].
    exact (tt, (sa; (sorted, box (conj eq_refl relevance)))).
  - cbn [direct_cast_view].
    rewrite K.read_context_length.
    apply (LN.infer_let_traced_sound wfΣ hInj hHeads hNorm hComparison declarations translated unfolds unfolds_valid valid_sort valid_instance valid_instance_spec valid_sort_spec); [now apply IH|now apply IH|].
    intros sa X v sorted erasure typed erased relevance.
    rewrite <- erasure, <- erased.
    change (LN.traced_inference (cf := cf) (gc := gc) (Σ := Σ) declarations valid_instance (vdef na sa v X :: Γ) t (direct_cast_view declarations valid_instance t)
      (LN.infer_casts declarations universes unfolds valid_sort valid_instance guard
        (encoded_context (vdef na sa v X :: Γ)) t)).
    apply IH, All_local_env_snoc; [exact wfΓ|].
    exact (typed, (sa; (sorted, box (conj eq_refl relevance)))).
  - cbn [direct_cast_view].
    destruct args as [|arg args].
    { intros result declined.
      apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in declined; discriminate. }
    destruct (Ast.isApp f) eqn:head_shape.
    { intros result declined.
      apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in declined; discriminate. }
    cbn beta iota zeta. rewrite K.read_context_length.
    destruct (direct_saturated declarations f (length (arg :: args))) eqn:saturated.
    + eapply (LN.infer_casts_saturated_traced wfΣ declarations translated unfolds valid_sort valid_instance); try eassumption.
      clear saturated.
      induction (arg :: args) as [|a rest correct].
      * constructor.
      * constructor; [|exact correct]. split; [reflexivity|].
        intros A s sorted observed.
        eapply (LN.traced_check_sound wfΣ hInj hHeads hNorm hComparison declarations translated unfolds unfolds_valid valid_sort valid_instance); [exact valid_instance_spec|exact valid_sort_spec|now apply IH|exact sorted|exact observed].
    + assert (source_app : Ast.mkApps f (arg :: args) = Ast.tApp f (arg :: args)).
      { destruct f; try discriminate head_shape; reflexivity. }
      rewrite <- source_app.
      pose (aligned := map (fun raw => (raw, direct_cast_view declarations valid_instance raw)) (arg :: args)).
      assert (source_args : map fst aligned = arg :: args)
        by (unfold aligned; rewrite map_map; apply List.map_id).
      assert (erased_args : map snd aligned = map (direct_cast_view declarations valid_instance) (arg :: args))
        by (unfold aligned; now rewrite map_map).
      rewrite <- source_args at 1. rewrite <- erased_args.
      eapply (HT.apply_arguments_with_trace_sound wfΣ hInj hHeads hNorm hComparison declarations translated unfolds unfolds_valid exposed_head valid_sort valid_instance); try eassumption; [now apply IH|].
      unfold aligned. clear saturated source_app source_args erased_args aligned.
      induction (arg :: args) as [|a rest correct].
      * constructor.
      * constructor; [|exact correct]. split; [reflexivity|now apply IH].
  - rewrite K.read_context_length. eapply (LN.infer_global_view_traced wfΣ declarations translated unfolds guard valid_sort valid_instance); [exact valid_instance_spec|exact I|exact wfΓ|].
    intros _. eapply infer_encoded_traced; eassumption.
  - rewrite K.read_context_length. eapply (LN.infer_global_view_traced wfΣ declarations translated unfolds guard valid_sort valid_instance); [exact valid_instance_spec|exact I|exact wfΓ|].
    intros _. eapply infer_encoded_traced; eassumption.
  - eapply (LN.infer_casts_case_with_trace wfΣ hInj hHeads hNorm hComparison declarations translated unfolds unfolds_valid guard valid_sort valid_instance); [exact valid_instance_spec|exact valid_sort_spec|exact wfΓ| | | |now apply IH|].
    + destruct pred as [instance params names motive inversion].
      induction params as [|a rest correct].
      * constructor.
      * constructor; [now apply IH|exact correct].
    + destruct pred as [instance params names motive [indices|]];
        cbn [Ast.pinvert]; intros inversion selected;
        [injection selected as <-|discriminate].
      induction indices as [|a rest correct].
      * constructor.
      * constructor; [now apply IH|exact correct].
    + intros Δ wfΔ _. now apply IH.
    + induction branches as [|[names body] rest correct].
      * constructor.
      * constructor; [|exact correct]. intros Δ wfΔ _. now apply IH.
  - cbn [direct_cast_view]. rewrite K.read_context_length.
    eapply (HT.infer_projection_with_trace_sound wfΣ hInj hHeads hNorm hComparison declarations translated unfolds exposed_head valid_instance); try eassumption. now apply IH.
  - cbn [direct_cast_view]. rewrite K.read_context_length.
    pose (adapt := TemplateBasicAst.map_def
      (direct_cast_view declarations valid_instance) (direct_cast_view declarations valid_instance)).
    pose (infer_in := LN.infer_casts declarations universes unfolds valid_sort valid_instance guard).
    change (LN.traced_inference (cf := cf) (gc := gc) (Σ := Σ) declarations valid_instance Γ (if false then Ast.tCoFix defs n else Ast.tFix defs n) (if false then Ast.tCoFix (map adapt defs) n else Ast.tFix (map adapt defs) n)
      (LN.infer_recursive declarations universes unfolds valid_sort valid_instance guard (encoded_context Γ) false
        (LN.read_signatures Γ (map adapt defs)) defs n
        (map (fun d => LN.infer_recursive_signature declarations universes unfolds valid_sort valid_instance false
          (fun _ => infer_in (encoded_context Γ) d.(TemplateBasicAst.dtype))
          (fun _ t inner => infer_in inner t)
          (fun _ inner t => K.read (length inner) (direct_cast_view declarations valid_instance t))
          true 0 d.(TemplateBasicAst.dtype) (encoded_context Γ) d.(TemplateBasicAst.rarg)) defs)
        ((fun inner => map (fun d => infer_in inner d.(TemplateBasicAst.dbody)) defs)
          (K.recursive_context (encoded_context Γ) (LN.read_signatures Γ (map adapt defs)))))).
    refine (Rec.infer_recursive_source_traced wfΣ hInj hHeads hNorm hComparison declarations translated
      unfolds unfolds_valid valid_sort valid_instance valid_instance_spec valid_sort_spec
      (direct_cast_view declarations valid_instance) guard guard_sound Γ wfΓ false defs n _
      (fun _ _ _ aligned => aligned)
      (fun inner => map (fun d => infer_in inner d.(TemplateBasicAst.dbody)) defs) _ _).
    + induction defs as [|d rest IHrest]; cbn [map]; constructor; [|exact IHrest].
      eapply (Rec.infer_recursive_signature_traced declarations unfolds valid_sort valid_instance Γ (adapt d) d);
        [exact (IH d.(TemplateBasicAst.dtype) Γ wfΓ)|].
      intros _ disabled. cbn [adapt TemplateBasicAst.map_def TemplateBasicAst.dtype TemplateBasicAst.rarg].
      eapply (Rec.infer_signature_traced wfΣ hInj hHeads hNorm hComparison declarations translated
        unfolds unfolds_valid valid_sort valid_instance valid_instance_spec valid_sort_spec disabled
        (fun _ _ => True) (fun _ _ _ _ => I) (direct_cast_view declarations valid_instance) (fun _ t => t));
        try exact I; try exact wfΓ; try reflexivity.
      * intros. now rewrite K.read_context_length.
      * intros k t ok. exact ok.
      * refine ((fix subterms (t : Ast.term) :
          Rec.signature_subterms_traced (cf := cf) (gc := gc) (Σ := Σ) declarations valid_instance (fun _ _ => True) (direct_cast_view declarations valid_instance)
            (fun _ t => t) (fun _ t inner => infer_in inner t) t
          := _) d.(TemplateBasicAst.dtype)).
        destruct t; cbn [Rec.signature_subterms_traced]; try exact I.
        -- split; [intros Ξ k aligned local; now apply IH|apply subterms].
        -- split; [intros Ξ k aligned local; now apply IH|].
           split; [intros Ξ k aligned local; now apply IH|apply subterms].
        -- split; [intros Ξ k aligned local; now apply IH|].
           split; [intros Ξ k aligned local; now apply IH|apply subterms].
    + intros Ξ wfΞ _. induction defs as [|d rest IHrest]; cbn [map]; constructor;
        [now apply IH|exact IHrest].
  - cbn [direct_cast_view]. rewrite K.read_context_length.
    pose (adapt := TemplateBasicAst.map_def
      (direct_cast_view declarations valid_instance) (direct_cast_view declarations valid_instance)).
    pose (infer_in := LN.infer_casts declarations universes unfolds valid_sort valid_instance guard).
    change (LN.traced_inference (cf := cf) (gc := gc) (Σ := Σ) declarations valid_instance Γ (if true then Ast.tCoFix defs n else Ast.tFix defs n) (if true then Ast.tCoFix (map adapt defs) n else Ast.tFix (map adapt defs) n)
      (LN.infer_recursive declarations universes unfolds valid_sort valid_instance guard (encoded_context Γ) true
        (LN.read_signatures Γ (map adapt defs)) defs n
        (map (fun d => LN.infer_recursive_signature declarations universes unfolds valid_sort valid_instance true
          (fun _ => infer_in (encoded_context Γ) d.(TemplateBasicAst.dtype))
          (fun _ t inner => infer_in inner t)
          (fun _ inner t => K.read (length inner) (direct_cast_view declarations valid_instance t))
          true 0 d.(TemplateBasicAst.dtype) (encoded_context Γ) d.(TemplateBasicAst.rarg)) defs)
        ((fun inner => map (fun d => infer_in inner d.(TemplateBasicAst.dbody)) defs)
          (K.recursive_context (encoded_context Γ) (LN.read_signatures Γ (map adapt defs)))))).
    refine (Rec.infer_recursive_source_traced wfΣ hInj hHeads hNorm hComparison declarations translated
      unfolds unfolds_valid valid_sort valid_instance valid_instance_spec valid_sort_spec
      (direct_cast_view declarations valid_instance) guard guard_sound Γ wfΓ true defs n _
      (fun _ _ _ aligned => aligned)
      (fun inner => map (fun d => infer_in inner d.(TemplateBasicAst.dbody)) defs) _ _).
    + induction defs as [|d rest IHrest]; cbn [map]; constructor; [|exact IHrest].
      eapply (Rec.infer_recursive_signature_traced declarations unfolds valid_sort valid_instance Γ (adapt d) d);
        [exact (IH d.(TemplateBasicAst.dtype) Γ wfΓ)|].
      discriminate.
    + intros Ξ wfΞ _. induction defs as [|d rest IHrest]; cbn [map]; constructor;
        [now apply IH|exact IHrest].
  - cbn [direct_cast_view]. rewrite K.read_context_length.
    pose (aligned := map (fun raw => (raw, direct_cast_view declarations valid_instance raw)) values).
    assert (source_values : map fst aligned = values)
      by (unfold aligned; rewrite map_map; apply List.map_id).
    assert (erased_values : map snd aligned = map (direct_cast_view declarations valid_instance) values)
      by (unfold aligned; now rewrite map_map).
    rewrite <- source_values at 1. rewrite <- erased_values.
    eapply (LN.infer_array_traced wfΣ hInj hHeads hNorm hComparison declarations translated unfolds unfolds_valid valid_sort valid_sort_spec valid_instance valid_instance_spec Γ wfΓ); [now apply IH|now apply IH|].
    unfold aligned. clear source_values erased_values aligned.
    induction values as [|v rest correct].
    + constructor.
    + constructor; [now apply IH|exact correct].
Qed.

(** Encoded inference records the provenance of the view it checks. The
    original-syntax branch retains the casts and their annotations. *)
Theorem infer_original_traced Γ raw :
  let view := direct_cast_view declarations valid_instance raw in
  let preserved := LN.original_guard_input_preserved declarations valid_instance raw in
  wf_local Σ Γ ->
  LN.traced_inference (Σ := Σ) declarations valid_instance Γ
    (if preserved then view else raw) view
    (LN.infer_original_with_policy declarations universes unfolds valid_sort valid_instance guard
      (encoded_context Γ) raw).
Proof.
  cbv zeta. intros wfΓ.
  unfold LN.infer_original_with_policy.
  destruct (LN.original_guard_input_preserved declarations valid_instance raw).
  - rewrite K.read_context_length. now apply infer_encoded_traced.
  - now apply infer_casts_traced.
Qed.

Theorem infer_original_reconstructed_sound Γ raw :
  wf_local Σ Γ ->
  LN.positive_inference (Σ := Σ) Γ (direct_cast_view declarations valid_instance raw)
    (LN.infer_original_with_policy declarations universes unfolds valid_sort valid_instance guard
      (encoded_context Γ) raw).
Proof.
  intros wfΓ. eapply LN.positive_inference_forget.
  exact (infer_original_traced Γ raw wfΓ).
Qed.

End CheckerSoundness.

Section ReferenceHeadTrace.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (declarations : Ast.Env.global_declarations)
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst Σ)) = Some declarations).

Lemma reference_head_with_reduction guard :
  HT.head_with_reduction (Σ := Σ) declarations (R.reference_leaves guard).
Proof.
  intros Γ source s result typed observed _.
  assert (sorted : Σ ⨾ Γ ⊢ tSort s : tSort (Sort.super s)).
  { apply type_Sort; [exact (typing_wf_local typed)|exact (PCUICWfUniverses.typing_wf_sort wfΣ typed)]. }
  assert (relevant : Sort.is_sprop (Sort.super s) = false) by (destruct s; reflexivity).
  eapply R.reference_head_sound_with_reduction; eassumption.
Qed.
End ReferenceHeadTrace.
