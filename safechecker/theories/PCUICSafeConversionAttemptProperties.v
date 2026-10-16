(* Distributed under the terms of the MIT license. *)
(** * Progress of executable comparison components

    These lemmas express each walk's progress in terms of its smaller
    component comparisons. The universal totality theorem must discharge
    those premises by induction over the retained certificates. *)
From MetaRocq.Utils Require Import utils.
From Equations Require Import Equations.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICCtxInst PCUICEquality
  PCUICGlobalEnv PCUICCases PCUICSize PCUICAnnotatedTypingUnique.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction
  PCUICNormalComplete PCUICComputationalNormalSound.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp PCUICSubstCongr.
From MetaRocq.SafeChecker Require Import PCUICEqualityDec PCUICConversionCongruence PCUICSafeConversionView.
Section Components.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥).
Lemma try_recursive_application_with_origins_total
    {Γ na sa sb dom cod f a na' sa' sb' dom' cod' f' a' T}
    (hl : ∥ typing Σ Γ (tApp na sa sb dom cod f a) T ∥)
    (hr : ∥ typing Σ Γ (tApp na' sa' sb' dom' cod' f' a') T ∥)
    {Δ R} (own : ∥ typing Σ Δ (tApp na' sa' sb' dom' cod' f' a') R ∥)
    (contexts : ∥ conv_ctx Σ Γ Δ ∥)
    (annots : eq_binder_annot na na')
    (sortsA : compare_sort Σ Conv sa sa') (wsA : wf_sort Σ sa) (wsA' : wf_sort Σ sa')
    (sortsB : compare_sort Σ Conv sb sb') (wsB : wf_sort Σ sb) (wsB' : wf_sort Σ sb')
    args args'
    (member : List.In (mk_app_annot na sa sb dom cod a) args)
    (member' : List.In (mk_app_annot na' sa' sb' dom' cod' a') args')
    (compare : forall q (origin : view_problem_origin q),
      recursive_spine_component Γ args q ->
      recursive_spine_component Δ args' (origin_problem origin) -> option (retained_view_result q))
    (compareHead : ∥ typing Σ Γ f (tProd na sa sb dom cod) ∥ ->
      ∥ typing Σ Γ f' (tProd na sa sb dom cod) ∥ ->
      ∥ typing Σ Δ f' (tProd na' sa' sb' dom' cod') ∥ ->
      option (recursive_comparison_result Γ f f' (tProd na sa sb dom cod)))
    (compare_total : forall q o l r, compare q o l r <> None)
    (head_total : forall l r own, compareHead l r own <> None) :
 try_recursive_application_with_origins wfΣ hl hr own contexts annots sortsA wsA wsA' sortsB wsB wsB'
   args args' member member' compare compareHead <> None.
Proof.
 unfold try_recursive_application_with_origins.
 cbv beta iota zeta.
 repeat (cbv beta iota zeta; first
 [ lazymatch goal with
   | |- context [compare ?q ?o ?l ?r] =>
     let result := fresh "result" in let computed := fresh "computed" in
     destruct (compare q o l r) as [result|] eqn:computed;
     [|exfalso; exact (compare_total q o l r computed)] end
 | lazymatch goal with
   | |- context [compareHead ?l ?r ?o] =>
     let result := fresh "result" in let computed := fresh "computed" in
     destruct (compareHead l r o) as [result|] eqn:computed;
     [|exfalso; exact (head_total l r o computed)] end
 | lazymatch goal with
   | |- context [retained_value_decision ?q ?v ?answer] =>
     destruct (retained_value_decision q v answer) end
 | progress cbn [option_map]
 | lazymatch goal with |- context [match ?answer with _ => _ end] => destruct answer end
 ]); try discriminate.
Qed.
End Components.

Section Definitions.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
  (hInj : ∥ Property1 Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥).
Context (parent : origin_view_problem (Σ := Σ)) (Γ Δ : context)
  (supported : origin_forest_supported parent)
  (leftSupported : view_problem_supported parent.(origin_request))
  (rightSupported : view_problem_supported (origin_problem parent.(request_origin)))
  (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
  (later_total : forall child lower, later child lower <> None).

Lemma try_origin_def_types_total Ξ Ξ' (contexts : ∥ conv_ctx Σ Γ Δ ∥) ds ds'
    (covered : retained_mfix_covered parent.(origin_request) Γ Ξ ds)
    (ownCovered : retained_mfix_covered (origin_problem parent.(request_origin)) Δ Ξ' ds')
    (frames : recursive_frames_agree ds ds' = true)
    (htypes : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥)
    (htypes' : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds' ∥)
    (ownTypes : ∥ All (on_def_type (lift_typing1 (typing Σ)) Δ) ds' ∥) :
 try_origin_def_types wfΣ hInj hNorm parent Γ Δ supported leftSupported rightSupported later
   Ξ Ξ' contexts ds ds' covered ownCovered frames htypes htypes' ownTypes <> None.
Proof.
 revert ds' covered ownCovered frames htypes htypes' ownTypes.
 induction ds as [|d ds IH]; intros ds' covered ownCovered frames htypes htypes' ownTypes;
   destruct ds' as [|d' ds']; try discriminate frames.
 - cbn [try_origin_def_types]. discriminate.
 - cbn [try_origin_def_types].
   repeat (cbv beta iota zeta; first
   [ lazymatch goal with |- context [later ?child ?lower] =>
       let answer := fresh "answer" in let computed := fresh "computed" in
       destruct (later child lower) as [answer|] eqn:computed;
       [|exfalso; exact (later_total child lower computed)] end
   | lazymatch goal with
     | |- context [try_origin_def_types ?w ?inj ?norm ?p ?g ?dd ?support ?sl ?sr ?next ?x ?y ?ctx
         ?xs ?ys ?cl ?cr ?fr ?ht ?hr ?ho] =>
       let answer := fresh "answer" in let computed := fresh "computed" in
       destruct (try_origin_def_types w inj norm p g dd support sl sr next x y ctx xs ys cl cr fr ht hr ho)
         as [answer|] eqn:computed;
       [|exfalso; exact (IH ys cl cr fr ht hr ho computed)] end
   | lazymatch goal with |- context [retained_value_decision ?q ?value ?answer] =>
       destruct (retained_value_decision q value answer) end
   | progress cbn [option_map]
   | lazymatch goal with |- context [match ?answer with _ => _ end] => destruct answer end
   ]); discriminate.
Qed.

Section Bodies.
Context (mfix mfix' : mfixpoint)
  (ccfix : ∥ cumul_ctx Σ (Γ ,,, fix_context mfix) (Γ ,,, fix_context mfix') ∥)
  (hwfix : ∥ wf_local Σ (Γ ,,, fix_context mfix) ∥)
  (elen : #|fix_context mfix'| = #|fix_context mfix|)
  (bodyContexts : ∥ conv_ctx Σ (Γ ,,, fix_context mfix) (Δ ,,, fix_context mfix') ∥).
Lemma try_origin_def_bodies_total (ds ds' : mfixpoint)
    (covered : retained_mfix_covered parent.(origin_request) Γ (fix_context mfix) ds)
    (ownCovered : retained_mfix_covered (origin_problem parent.(request_origin)) Δ (fix_context mfix') ds')
    (frames : recursive_frames_agree ds ds' = true)
    (relation : ∥ definition_type_relation Γ ds ds' ∥)
    (htypes : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥)
    (hbodies : ∥ All (on_def_body (lift_typing1 (typing Σ))
      (fix_context mfix) Γ) ds ∥)
    (hbodies' : ∥ All (on_def_body (lift_typing1 (typing Σ))
      (fix_context mfix') Γ) ds' ∥)
    (ownTypes : ∥ All (on_def_type (lift_typing1 (typing Σ)) Δ) ds' ∥)
    (ownBodies : ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Δ) ds' ∥)
 :
 try_origin_def_bodies wfΣ hInj hNorm parent Γ Δ supported leftSupported rightSupported later
   mfix mfix' ccfix hwfix elen bodyContexts ds ds' covered ownCovered frames relation
   htypes hbodies hbodies' ownTypes ownBodies <> None.
Proof.
 revert ds' covered ownCovered frames relation htypes hbodies hbodies' ownTypes ownBodies.
 induction ds as [|d ds IH]; intros ds' covered ownCovered frames relation htypes hbodies hbodies' ownTypes ownBodies;
   destruct ds' as [|d' ds']; try discriminate frames.
 - cbn [try_origin_def_bodies]. discriminate.
 - cbn [try_origin_def_bodies].
   repeat (cbv beta iota zeta; first
   [ lazymatch goal with |- context [later ?child ?lower] =>
       let answer := fresh "answer" in let computed := fresh "computed" in
       destruct (later child lower) as [answer|] eqn:computed;
       [|exfalso; exact (later_total child lower computed)] end
   | lazymatch goal with
     | |- context [try_origin_def_bodies ?w ?inj ?norm ?p ?g ?dd ?support ?sl ?sr ?next ?mf ?mf' ?cc ?hw ?len ?bctx
         ?xs ?ys ?cl ?cr ?fr ?rel ?ht ?hb ?hb' ?ot ?ob] =>
       let answer := fresh "answer" in let computed := fresh "computed" in
       destruct (try_origin_def_bodies w inj norm p g dd support sl sr next mf mf' cc hw len bctx
         xs ys cl cr fr rel ht hb hb' ot ob) as [answer|] eqn:computed;
       [|exfalso; exact (IH ys cl cr fr rel ht hb hb' ot ob computed)] end
   | lazymatch goal with |- context [retained_value_decision ?q ?value ?answer] =>
       destruct (retained_value_decision q value answer) end
   | progress cbn [option_map]
   | lazymatch goal with |- context [match ?answer with _ => _ end] => destruct answer end
   ]); discriminate.
Qed.
End Bodies.
End Definitions.

Section Blocks.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
  (hInj : ∥ Property1 Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥).
Lemma try_origin_recursive_definitions_total (parent : origin_view_problem (Σ := Σ)) Γ Δ ds ds'
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
    (contexts : ∥ conv_ctx Σ Γ Δ ∥)
    (covered : retained_mfix_covered parent.(origin_request) Γ (fix_context ds) ds)
    (ownCovered : retained_mfix_covered (origin_problem parent.(request_origin)) Δ (fix_context ds') ds')
    (frames : recursive_frames_agree ds ds' = true)
    (hwfix : ∥ wf_local Σ (Γ ,,, fix_context ds) ∥)
    (hwfix' : ∥ wf_local Σ (Γ ,,, fix_context ds') ∥)
    (htypes : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥)
    (htypes' : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds' ∥)
    (hbodies : ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds ∥)
    (hbodies' : ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds') Γ) ds' ∥)
    (ownTypes : ∥ All (on_def_type (lift_typing1 (typing Σ)) Δ) ds' ∥)
    (ownBodies : ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds') Δ) ds' ∥)
    (later_total : forall child lower, later child lower <> None) :
 try_origin_recursive_definitions wfΣ hInj hNorm parent Γ Δ ds ds' supported later contexts
   covered ownCovered frames hwfix hwfix' htypes htypes' hbodies hbodies' ownTypes ownBodies <> None.
Proof.
 unfold try_origin_recursive_definitions.
 repeat (cbv beta iota zeta; first
 [ lazymatch goal with
   | |- context [try_origin_def_types ?w ?inj ?norm ?p ?g ?dd ?support ?sl ?sr ?next ?x ?y ?ctx
       ?xs ?ys ?cl ?cr ?fr ?ht ?hr ?ho] =>
     let answer := fresh "answer" in let computed := fresh "computed" in
     destruct (try_origin_def_types w inj norm p g dd support sl sr next x y ctx xs ys cl cr fr ht hr ho)
       as [answer|] eqn:computed;
     [|exfalso; exact (try_origin_def_types_total w inj norm p g dd support sl sr next later_total
        x y ctx xs ys cl cr fr ht hr ho computed)] end
 | lazymatch goal with
   | |- context [try_origin_def_bodies ?w ?inj ?norm ?p ?g ?dd ?support ?sl ?sr ?next ?mf ?mf' ?cc ?hw ?len ?bctx
       ?xs ?ys ?cl ?cr ?fr ?rel ?ht ?hb ?hb' ?ot ?ob] =>
     let answer := fresh "answer" in let computed := fresh "computed" in
     destruct (try_origin_def_bodies w inj norm p g dd support sl sr next mf mf' cc hw len bctx
       xs ys cl cr fr rel ht hb hb' ot ob) as [answer|] eqn:computed;
     [|exfalso; exact (try_origin_def_bodies_total w inj norm p g dd support sl sr next later_total
        mf mf' cc hw len bctx xs ys cl cr fr rel ht hb hb' ot ob computed)] end
 | lazymatch goal with |- context [match ?answer with _ => _ end] => destruct answer end
 ]); discriminate.
Qed.
End Blocks.

Section Spines.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥).
Lemma try_origin_recursive_spine_total Γ Δ args args'
    (compare : forall q (origin : view_problem_origin q),
      recursive_spine_component Γ args q -> recursive_spine_component Δ args' (origin_problem origin) ->
      option (retained_view_result q))
    (block : forall t u A s R sr, ∥ typing Σ Γ t A ∥ -> ∥ typing Σ Γ u A ∥ ->
      ∥ typing Σ Γ A (tSort s) ∥ -> ∥ typing Σ Δ u R ∥ -> ∥ typing Σ Δ R (tSort sr) ∥ ->
      option (recursive_comparison_result Γ t u A))
    (compare_total : forall q o l r, compare q o l r <> None)
    (contexts : ∥ conv_ctx Σ Γ Δ ∥)
    (t u A : term) s R sr
    (included : forall a, List.In a (arguments t) -> List.In a args)
    (included' : forall a, List.In a (arguments u) -> List.In a args')
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥)
    (own : ∥ typing Σ Δ u R ∥) (ownSort : ∥ typing Σ Δ R (tSort sr) ∥)
    (block_total : forall A s R sr ht hu hs own ownSort,
      block (head t) (head u) A s R sr ht hu hs own ownSort <> None)
    (recursive : match head t with tFix _ _ | tCoFix _ _ => True | _ => False end)
    (same_heads : neutral_heads_eqb t u = true) :
 try_origin_recursive_spine wfΣ Γ Δ args args' compare block contexts t u A s R sr
   included included' ht hu hAs own ownSort <> None.
Proof.
 revert u A s R sr included included' ht hu hAs own ownSort block_total recursive same_heads.
 induction t; intros other A0 s0 R0 sr0 included included' ht hu hAs own ownSort block_total recursive same_heads.
 all: try solve [cbn [head decompose_app] in recursive; contradiction].
 - assert (prefixRecursive : match head t3 with tFix _ _ | tCoFix _ _ => True | _ => False end).
   { rewrite <- (head_tapp (mk_app_annot na sA sB t1 t2 t4) t3). exact recursive. }
   cbn [try_origin_recursive_spine].
   destruct (Classes.eq_dec (tApp na sA sB t1 t2 t3 t4) other) as [equal|different]; [discriminate|].
   destruct other; cbn [neutral_heads_eqb] in same_heads; try discriminate same_heads.
   cbn.
   generalize (application_annotations_refuted wfΣ ht hu).
   intros reject. revert reject.
   destruct (binder_sorts_agree na sA sB na0 sA0 sB0)
     as [[annots [sortsA [wsA [wsA' [sortsB [wsB wsB']]]]]]|]; intros reject; [|discriminate].
   apply try_recursive_application_with_origins_total; [exact compare_total|].
   intros headL headR headOwn. cbv beta.
   eapply IHt3; [|exact prefixRecursive|exact same_heads].
   pose proof (head_tapp (mk_app_annot na sA sB t1 t2 t4) t3) as prefixL.
   change (head (tApp na sA sB t1 t2 t3 t4) = head t3) in prefixL.
   pose proof (head_tapp (mk_app_annot na0 sA0 sB0 other1 other2 other4) other3) as prefixR.
   change (head (tApp na0 sA0 sB0 other1 other2 other3 other4) = head other3) in prefixR.
   rewrite prefixL, prefixR in block_total. exact block_total.
 - cbn [try_origin_recursive_spine].
   destruct (Classes.eq_dec (tFix mfix idx) other); [discriminate|].
   destruct other; cbn [neutral_heads_eqb] in same_heads; try discriminate same_heads.
   cbn [head decompose_app] in block_total. apply block_total.
 - cbn [try_origin_recursive_spine].
   destruct (Classes.eq_dec (tCoFix mfix idx) other); [discriminate|].
   destruct other; cbn [neutral_heads_eqb] in same_heads; try discriminate same_heads.
   cbn [head decompose_app] in block_total. apply block_total.
Qed.
End Spines.
Section BareBlocks.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
  (hInj : ∥ Property1 Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥).

Lemma reject_neutral_metadata_none Γ t u :
 reject_neutral_metadata (Σ := Σ) Γ t u = None -> neutral_metadata_agree (Σ := Σ) t u = true.
Proof.
 unfold reject_neutral_metadata.
 generalize (neutral_metadata_conversion (Σ := Σ) Γ t u).
 intros reflected. revert reflected.
 destruct (neutral_metadata_agree (Σ := Σ) t u) eqn:checked; intros reflected absent;
   [reflexivity|discriminate absent].
Qed.

Lemma boolean_check_progress {X : Type} (b : bool)
    (yes : b = true -> option X) (no : b = false -> option X)
    (checked : b = true) (progress : forall evidence, yes evidence <> None) :
    (if b as result return b = result -> option X then yes else no) eq_refl <> None.
Proof. destruct b; [apply progress|discriminate checked]. Qed.

Lemma try_origin_recursive_block_total (parent : origin_view_problem (Σ := Σ))
    Γ Δ ds ds' args args'
    (contexts : ∥ conv_ctx Σ Γ Δ ∥)
    (covered : recursive_walks_covered parent.(origin_request) Γ ds args)
    (ownCovered : recursive_walks_covered (origin_problem parent.(request_origin)) Δ ds' args')
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
    (later_total : forall child lower, later child lower <> None)
    (coinductive : bool) idx idx' A s R sr
    (ht : ∥ typing Σ Γ (if coinductive then tCoFix ds idx else tFix ds idx) A ∥)
    (hu : ∥ typing Σ Γ (if coinductive then tCoFix ds' idx' else tFix ds' idx') A ∥)
    (hs : ∥ typing Σ Γ A (tSort s) ∥)
    (own : ∥ typing Σ Δ (if coinductive then tCoFix ds' idx' else tFix ds' idx') R ∥)
    (ownSort : ∥ typing Σ Δ R (tSort sr) ∥) :
 try_origin_recursive_block wfΣ hInj hNorm parent Γ Δ ds ds' args args' contexts covered ownCovered supported later
   (if coinductive then tCoFix ds idx else tFix ds idx) (if coinductive then tCoFix ds' idx' else tFix ds' idx')
   A s R sr ht hu hs own ownSort <> None.
Proof.
 unfold try_origin_recursive_block.
 destruct (reject_neutral_metadata Γ (if coinductive then tCoFix ds idx else tFix ds idx)
   (if coinductive then tCoFix ds' idx' else tFix ds' idx')) as [[error no]|] eqn:metadata; [discriminate|].
 pose proof (reject_neutral_metadata_none Γ _ _ metadata) as sameMetadata.
 destruct coinductive; cbn [neutral_metadata_agree] in sameMetadata.
 all: apply andb_true_iff in sameMetadata as [indices frames].
 all: apply eqb_eq in indices; subst idx'.
 all: eapply boolean_check_progress; [apply eqb_refl|intro indexCheck].
 all: eapply boolean_check_progress; [exact frames|intro frameCheck].
 all: eapply boolean_check_progress; [apply eqb_refl|intro leftCheck].
 all: eapply boolean_check_progress; [apply eqb_refl|intro rightCheck].
 all: repeat (cbv beta iota zeta; first
 [ lazymatch goal with
   | |- context [try_origin_recursive_definitions ?w ?inj ?norm ?p ?g ?dd ?xs ?ys ?support ?next ?ctx
       ?cl ?cr ?fr ?hw ?hw' ?ht ?ht' ?hb ?hb' ?ot ?ob] =>
     let answer := fresh "answer" in let computed := fresh "computed" in
     destruct (try_origin_recursive_definitions w inj norm p g dd xs ys support next ctx cl cr fr hw hw' ht ht' hb hb' ot ob)
       as [answer|] eqn:computed;
     [|exfalso; exact (try_origin_recursive_definitions_total w inj norm p g dd xs ys support next ctx
         cl cr fr hw hw' ht ht' hb hb' ot ob later_total computed)] end
 | lazymatch goal with |- context [match ?answer with _ => _ end] => destruct answer end
 ]); discriminate.
Qed.

Lemma try_compare_origin_recursive_walks_total (parent : origin_view_problem (Σ := Σ)) ds args ds' args'
    (spine : arguments parent.(origin_request).(problem_left) = args)
    (spine' : arguments parent.(origin_request).(problem_right) = args')
    (covered : recursive_walks_covered parent.(origin_request) parent.(origin_request).(problem_context) ds args)
    (ownCovered : recursive_walks_covered (origin_problem parent.(request_origin)) parent.(request_origin).(origin_context) ds' args')
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
    (later_total : forall child lower, later child lower <> None)
    (coinductive : bool) idx idx'
    (leftHead : head parent.(origin_request).(problem_left) =
      if coinductive then tCoFix ds idx else tFix ds idx)
    (rightHead : head parent.(origin_request).(problem_right) =
      if coinductive then tCoFix ds' idx' else tFix ds' idx')
    (same_heads : neutral_heads_eqb parent.(origin_request).(problem_left) parent.(origin_request).(problem_right) = true) :
 try_compare_origin_recursive_walks wfΣ hInj hNorm parent ds args ds' args' spine spine' covered ownCovered supported later <> None.
Proof.
 unfold try_compare_origin_recursive_walks.
 eapply try_origin_recursive_spine_total.
 - intros q origin component ownComponent. cbv beta.
   apply (later_total {| origin_request := q; request_origin := origin |}).
 - intros A0 s0 R0 sr0 headL headR hs own ownSort. cbv beta.
   revert headL headR own. rewrite leftHead, rightHead. intros headL headR own.
   eapply try_origin_recursive_block_total; exact later_total.
 - rewrite leftHead. destruct coinductive; exact I.
 - exact same_heads.
Qed.
End BareBlocks.

Lemma pair_check_progress {A B X : Type} (pair : A * B)
    (next : forall a b, pair = (a,b) -> option X) a b
    (checked : pair = (a,b)) (progress : forall evidence, next a b evidence <> None) :
    (match pair as actual return pair = actual -> option X with
     | (a,b) => next a b end) eq_refl <> None.
Proof. destruct pair as [x y]. injection checked as -> ->. apply progress. Qed.

Section RecursiveDriver.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
  (hInj : ∥ Property1 Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).

Lemma try_origin_recursive_optional_fix_total (guards : typed_view_attempt (Σ := Σ))
    (parent : origin_view_problem (Σ := Σ))
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
    (later_total : forall child lower, later child lower <> None)
    ds idx args ds' idx' args'
    (leftSpine : decompose_app parent.(origin_request).(problem_left) = (tFix ds idx,args))
    (rightSpine : decompose_app parent.(origin_request).(problem_right) = (tFix ds' idx',args'))
    (same_heads : neutral_heads_eqb parent.(origin_request).(problem_left) parent.(origin_request).(problem_right) = true)
    (frame_present : try_origin_neutral_frame wfΣ hInj hNorm hComparison guards parent supported <> None) :
 try_origin_recursive_optional wfΣ hInj hNorm hComparison guards parent supported later <> None.
Proof.
 unfold try_origin_recursive_optional.
 eapply pair_check_progress; [exact leftSpine|intro leftEvidence].
 eapply pair_check_progress; [exact rightSpine|intro rightEvidence].
 cbv beta iota zeta.
 destruct (try_origin_neutral_frame wfΣ hInj hNorm hComparison guards parent supported)
   as [frame|] eqn:frameFound; [|exfalso; apply frame_present; reflexivity].
 cbv beta iota zeta.
 lazymatch goal with
 | |- context [try_compare_origin_recursive_walks ?w ?inj ?norm ?p ?xs ?as0 ?ys ?as1 ?argsL ?argsR ?cl ?cr ?support ?next] =>
   let answer := fresh "answer" in let computed := fresh "computed" in
   destruct (try_compare_origin_recursive_walks w inj norm p xs as0 ys as1 argsL argsR cl cr support next)
     as [answer|] eqn:computed;
   [cbn [option_map]; discriminate|exfalso;
    eapply (try_compare_origin_recursive_walks_total w inj norm p xs as0 ys as1 argsL argsR cl cr support next
      later_total false idx idx');
    [unfold head; rewrite leftSpine; reflexivity
    |unfold head; rewrite rightSpine; reflexivity
    |exact same_heads|exact computed]]
 end.
Qed.
Lemma value_check_progress {X : Type} (kind : comparison_request_kind)
    (value : kind = CompareValue -> option X) (neutral : kind = CompareNeutral -> option X)
    (checked : kind = CompareValue) (progress : forall evidence, value evidence <> None) :
    (match kind as actual return kind = actual -> option X with
     | CompareValue => value | CompareNeutral => neutral end) eq_refl <> None.
Proof. destruct kind; [apply progress|discriminate checked]. Qed.

Lemma boolean_false_check_progress {X : Type} (b : bool)
    (yes : b = true -> option X) (no : b = false -> option X)
    (checked : b = false) (progress : forall evidence, no evidence <> None) :
    (if b as result return b = result -> option X then yes else no) eq_refl <> None.
Proof. destruct b; [discriminate checked|apply progress]. Qed.

Lemma try_origin_recursive_optional_cofix_total (guards : typed_view_attempt (Σ := Σ))
    (parent : origin_view_problem (Σ := Σ))
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
    (later_total : forall child lower, later child lower <> None)
    ds idx args ds' idx' args'
    (leftSpine : decompose_app parent.(origin_request).(problem_left) = (tCoFix ds idx,args))
    (rightSpine : decompose_app parent.(origin_request).(problem_right) = (tCoFix ds' idx',args'))
    (same_heads : neutral_heads_eqb parent.(origin_request).(problem_left) parent.(origin_request).(problem_right) = true)
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (positive_present : decide_positive_type_typed_using wfΣ hInj hNorm hComparison guards
      parent.(origin_request).(problem_type_sorted) <> None)
    (own_positive_present : decide_positive_type_typed_using wfΣ hInj hNorm hComparison guards
      parent.(request_origin).(origin_type_sorted) <> None)
    (opaque_left_present : guarded_opaque_head_using wfΣ hInj hNorm hComparison guards _
      parent.(origin_request).(problem_left_typed) <> None)
    (opaque_right_present : guarded_opaque_head_using wfΣ hInj hNorm hComparison guards _
      parent.(origin_request).(problem_right_typed) <> None) :
 try_origin_recursive_optional wfΣ hInj hNorm hComparison guards parent supported later <> None.
Proof.
 unfold try_origin_recursive_optional.
 eapply pair_check_progress; [exact leftSpine|intro leftEvidence].
 eapply pair_check_progress; [exact rightSpine|intro rightEvidence].
 cbv beta iota zeta.
 eapply value_check_progress; [exact value|intro kindEvidence].
 eapply boolean_false_check_progress; [exact nonproof|intro sortEvidence].
 destruct (decide_positive_type_typed_using wfΣ hInj hNorm hComparison guards parent.(origin_request).(problem_type_sorted))
   as [positive|]; [|exfalso; apply positive_present; reflexivity].
 destruct (decide_positive_type_typed_using wfΣ hInj hNorm hComparison guards parent.(request_origin).(origin_type_sorted))
   as [ownPositive|]; [|exfalso; apply own_positive_present; reflexivity].
 cbv beta iota zeta.
 lazymatch goal with
 | |- context [try_compare_origin_recursive_walks ?w ?inj ?norm ?p ?xs ?as0 ?ys ?as1 ?argsL ?argsR ?cl ?cr ?support ?next] =>
   let answer := fresh "answer" in let computed := fresh "computed" in
   destruct (try_compare_origin_recursive_walks w inj norm p xs as0 ys as1 argsL argsR cl cr support next)
     as [answer|] eqn:computed;
   [|exfalso;
    eapply (try_compare_origin_recursive_walks_total w inj norm p xs as0 ys as1 argsL argsR cl cr support next
      later_total true idx idx');
    [unfold head; rewrite leftSpine; reflexivity
    |unfold head; rewrite rightSpine; reflexivity
    |exact same_heads|exact computed]]
 end.
 destruct answer as [yes|[error no]]; [discriminate|].
 destruct (guarded_opaque_head_using wfΣ hInj hNorm hComparison guards _ parent.(origin_request).(problem_left_typed));
   [|exfalso; apply opaque_left_present; reflexivity].
 destruct (guarded_opaque_head_using wfΣ hInj hNorm hComparison guards _ parent.(origin_request).(problem_right_typed));
   [discriminate|exfalso; apply opaque_right_present; reflexivity].
Qed.

End RecursiveDriver.

Section ArgumentLookup.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥).

Lemma find_retained_argument_prefix_total (parent : view_problem (Σ := Σ)) Γ target Δ tel s args
    (hsub : ∥ conv_subslet2 (Σ := Σ) Γ s s Δ Δ ∥)
    (hwf : ∥ wf_local Σ (Γ ,,, Δ ,,, List.rev tel) ∥)
    (typed : ∥ ctx_inst (typing Σ) Γ args (subst_telescope s 0 tel) ∥)
    (covered : retained_args_covered parent Γ args (subst_telescope s 0 tel))
    (supported : view_problem_supported parent)
    (member : List.In target args) :
 find_retained_argument_prefix wfΣ parent Γ target Δ tel s args hsub hwf typed covered supported <> None.
Proof.
 revert Δ s args hsub hwf typed covered member.
 induction tel as [|decl tel IH]; intros Δ s args hsub hwf typed covered member.
 - destruct typed as [typed]. cbn [subst_telescope] in typed. inversion typed; subst. contradiction.
 - destruct decl as [na [body|] T sd].
   + cbn [find_retained_argument_prefix]. apply IH. exact member.
   + destruct args as [|a args]; [contradiction|].
     destruct (Classes.eq_dec a target) as [same|different].
     * subst target. cbn [find_retained_argument_prefix].
       eapply boolean_check_progress; [apply eqb_refl|intro evidence; discriminate].
     * assert (notSame : eqb a target = false).
       { destruct (eqb a target) eqn:checked; [|reflexivity].
         exfalso. apply different. exact (eqb_eq _ _ checked). }
       assert (tailMember : List.In target args).
       { destruct member as [same|member]; [contradiction|exact member]. }
       cbn [find_retained_argument_prefix].
       eapply boolean_false_check_progress; [exact notSame|intro evidence].
       apply IH. exact tailMember.
Qed.

Lemma find_retained_argument_total (parent : view_problem (Σ := Σ)) Γ target tel args
    (hwf : ∥ wf_local Σ (Γ ,,, List.rev tel) ∥)
    (typed : ∥ ctx_inst (typing Σ) Γ args tel ∥)
    (covered : retained_args_covered parent Γ args tel)
    (supported : view_problem_supported parent)
    (member : List.In target args) :
 find_retained_argument wfΣ parent Γ target tel args hwf typed covered supported <> None.
Proof. unfold find_retained_argument. apply find_retained_argument_prefix_total. exact member. Qed.
End ArgumentLookup.

Section Telescopes.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥) (Γ : context).
Context (support : telescope_walk_support)
  (compare : attempt_supported_prefix_comparator (Σ := Σ) Γ support)
  (originalRight : list term)
  (compare_total : forall na a b B sd args tel cover ha hb hB,
    List.In b originalRight -> compare na a b B sd args tel cover ha hb hB <> None).

Lemma try_supported_prefix_result_total Δ tel s s' args args'
    (hsub : ∥ conv_subslet2 (Σ := Σ) Γ s s' Δ Δ ∥)
    (hwf : ∥ wf_local Σ (Γ ,,, Δ ,,, List.rev tel) ∥)
    (hleft : ∥ ctx_inst (typing Σ) Γ args (subst_telescope s 0 tel) ∥)
    (hright : ∥ ctx_inst (typing Σ) Γ args' (subst_telescope s' 0 tel) ∥)
    (covered : support.(telescope_covered) args (subst_telescope s 0 tel))
    (included : forall a, List.In a args' -> List.In a originalRight) :
 try_supported_prefix_result wfΣ Γ support compare Δ tel s s' args args' hsub hwf hleft hright covered <> None.
Proof.
 revert Δ s s' args args' hsub hwf hleft hright covered included.
 induction tel as [|decl tel IH]; intros Δ s s' args args' hsub hwf hleft hright covered included.
 - cbn [try_supported_prefix_result]. discriminate.
 - destruct decl as [na [body|] T sd].
   + cbn [try_supported_prefix_result].
     repeat (cbv beta iota zeta; first
     [ lazymatch goal with
       | |- context [try_supported_prefix_result ?w ?g ?sp ?cmp ?delta ?tail ?leftS ?rightS ?leftArgs ?rightArgs
           ?sub ?local ?hl ?hr ?cover] =>
         let answer := fresh "answer" in let computed := fresh "computed" in
         destruct (try_supported_prefix_result w g sp cmp delta tail leftS rightS leftArgs rightArgs sub local hl hr cover)
           as [answer|] eqn:computed;
         [|exfalso; exact (IH delta leftS rightS leftArgs rightArgs sub local hl hr cover included computed)] end
     | lazymatch goal with |- context [match ?answer with _ => _ end] => destruct answer end
     ]); discriminate.
   + destruct args as [|a args].
     { exfalso. pose proof (ctx_inst_cons_move hleft) as [missing]. depelim missing. }
     destruct args' as [|a' args'].
     { exfalso. pose proof (ctx_inst_cons_move hright) as [missing]. depelim missing. }
     assert (headIncluded : List.In a' originalRight) by (apply included; now left).
     assert (tailIncluded : forall x, List.In x args' -> List.In x originalRight).
     { intros x member. apply included. now right. }
     cbn [try_supported_prefix_result].
     repeat (cbv beta iota zeta; first
     [ lazymatch goal with
       | |- context [compare ?n ?a0 ?b ?B ?sd0 ?rest ?tail ?cover ?ha ?hb ?hB] =>
         let answer := fresh "answer" in let computed := fresh "computed" in
         destruct (compare n a0 b B sd0 rest tail cover ha hb hB) as [answer|] eqn:computed;
         [|exfalso; exact (compare_total n a0 b B sd0 rest tail cover ha hb hB headIncluded computed)] end
     | lazymatch goal with
       | |- context [try_supported_prefix_result ?w ?g ?sp ?cmp ?delta ?tail ?leftS ?rightS ?leftArgs ?rightArgs
           ?sub ?local ?hl ?hr ?cover] =>
         let answer := fresh "answer" in let computed := fresh "computed" in
         destruct (try_supported_prefix_result w g sp cmp delta tail leftS rightS leftArgs rightArgs sub local hl hr cover)
           as [answer|] eqn:computed;
         [|exfalso; exact (IH delta leftS rightS leftArgs rightArgs sub local hl hr cover tailIncluded computed)] end
     | lazymatch goal with |- context [match ?answer with _ => _ end] => destruct answer end
     ]); discriminate.
Qed.

Lemma try_supported_telescope_result_total tel args args'
    (hwf : ∥ wf_local Σ (Γ ,,, List.rev tel) ∥)
    (hleft : ∥ ctx_inst (typing Σ) Γ args tel ∥)
    (hright : ∥ ctx_inst (typing Σ) Γ args' tel ∥)
    (covered : support.(telescope_covered) args tel)
    (included : forall a, List.In a args' -> List.In a originalRight) :
 try_supported_telescope_result wfΣ Γ support compare tel args args' hwf hleft hright covered <> None.
Proof.
 unfold try_supported_telescope_result.
 lazymatch goal with
 | |- context [try_supported_prefix_result ?w ?g ?sp ?cmp ?delta ?tail ?leftS ?rightS ?leftArgs ?rightArgs
       ?sub ?local ?hl ?hr ?cover] =>
   let answer := fresh "answer" in let computed := fresh "computed" in
   destruct (try_supported_prefix_result w g sp cmp delta tail leftS rightS leftArgs rightArgs sub local hl hr cover)
     as [answer|] eqn:computed;
   [cbn [option_map]; discriminate|exfalso;
    exact (try_supported_prefix_result_total delta tail leftS rightS leftArgs rightArgs sub local hl hr cover included computed)]
 end.
Qed.
End Telescopes.

Section PairedTelescopes.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥).
Context (parent : origin_view_problem (Σ := Σ)) ownTel ownArgs
    (ownWf : ∥ wf_local Σ (parent.(request_origin).(origin_context) ,,, List.rev ownTel) ∥)
    (ownTyped : ∥ ctx_inst (typing Σ) parent.(request_origin).(origin_context) ownArgs ownTel ∥)
    (ownCovered : retained_args_covered (origin_problem parent.(request_origin))
      parent.(request_origin).(origin_context) ownArgs ownTel)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
    (later_total : forall child lower, later child lower <> None).

Lemma try_origin_prefix_comparator_total na a b B sd args tel covered ha hb hB
    (member : List.In b ownArgs) :
 try_origin_prefix_comparator wfΣ parent ownTel ownArgs ownWf ownTyped ownCovered supported later
   na a b B sd args tel covered ha hb hB <> None.
Proof.
 unfold try_origin_prefix_comparator. cbv beta iota zeta.
 lazymatch goal with
 | |- context [find_retained_argument ?w ?p ?g ?target ?types ?values ?local ?typed ?cover ?support] =>
   let argument := fresh "argument" in let computed := fresh "computed" in
   destruct (find_retained_argument w p g target types values local typed cover support) as [argument|] eqn:computed;
   [|exfalso; exact (find_retained_argument_total w p g target types values local typed cover support member computed)]
 end.
 cbv beta iota zeta.
 lazymatch goal with |- context [later ?child ?lower] =>
   let answer := fresh "answer" in let computed := fresh "computed" in
   destruct (later child lower) as [answer|] eqn:computed;
   [cbn [option_map]; discriminate|exfalso; exact (later_total child lower computed)]
 end.
Qed.

Lemma try_origin_telescope_total tel args args'
    (local : ∥ wf_local Σ (parent.(origin_request).(problem_context) ,,, List.rev tel) ∥)
    (leftTyped : ∥ ctx_inst (typing Σ) parent.(origin_request).(problem_context) args tel ∥)
    (rightTyped : ∥ ctx_inst (typing Σ) parent.(origin_request).(problem_context) args' tel ∥)
    (covered : retained_args_covered parent.(origin_request) parent.(origin_request).(problem_context) args tel)
    (included : forall a, List.In a args' -> List.In a ownArgs) :
 try_supported_telescope_result wfΣ parent.(origin_request).(problem_context)
   (retained_telescope_support parent.(origin_request).(problem_context) parent.(origin_request))
   (try_origin_prefix_comparator wfΣ parent ownTel ownArgs ownWf ownTyped ownCovered supported later)
   tel args args' local leftTyped rightTyped covered <> None.
Proof.
 eapply try_supported_telescope_result_total with (originalRight := ownArgs).
 - intros na a b B sd rest tail cover ha hb hB member.
   exact (try_origin_prefix_comparator_total na a b B sd rest tail cover ha hb hB member).
 - exact included.
Qed.
End PairedTelescopes.

Section ArgumentHeads.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
  (hInj : ∥ Property1 Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).
Lemma try_compare_origin_constructor_total (parent : origin_view_problem (Σ := Σ)) ind k inst args inst' args' md id cd result_inst params own_inst own_params
    (shape : parent.(origin_request).(problem_left) = tConstruct ind k inst args)
    (right_shape : parent.(origin_request).(problem_right) = tConstruct ind k inst' args')
    (type_shape : parent.(origin_request).(problem_type) = tInd ind result_inst params)
    (own_shape : parent.(request_origin).(origin_type) = tInd ind own_inst own_params)
    (declared : declared_constructor Σ (ind,k) md id cd)
    (nonrecord : eta_record id = false)
    (instances : cmp_universe_instance (compare_universe Σ Conv) inst inst')
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
    (later_total : forall child lower, later child lower <> None) :
 try_compare_origin_constructor wfΣ hInj hNorm hComparison parent ind k inst args inst' args' md id cd result_inst params own_inst own_params shape right_shape type_shape own_shape declared nonrecord instances value nonproof supported later <> None.
Proof.
 unfold try_compare_origin_constructor. cbv beta iota zeta.
 lazymatch goal with
 | |- context [try_supported_telescope_result ?w ?g ?support
     (try_origin_prefix_comparator ?w0 ?p ?ownTel ?ownArgs ?ownWf ?ownTyped ?ownCover ?sup ?next)
     ?tel ?leftArgs ?rightArgs ?local ?hl ?hr ?cover] =>
   let answer := fresh "answer" in let computed := fresh "computed" in
   destruct (try_supported_telescope_result w g support
     (try_origin_prefix_comparator w0 p ownTel ownArgs ownWf ownTyped ownCover sup next)
     tel leftArgs rightArgs local hl hr cover) as [answer|] eqn:computed;
   [destruct answer; discriminate|exfalso;
    exact (try_origin_telescope_total w0 p ownTel ownArgs ownWf ownTyped ownCover sup next later_total
      tel leftArgs rightArgs local hl hr cover (fun _ member => member) computed)]
 end.
Qed.
Lemma try_compare_origin_inductive_total (parent : origin_view_problem (Σ := Σ)) ind inst args inst' args' md id S0 S1
    (shape : parent.(origin_request).(problem_left) = tInd ind inst args)
    (right_shape : parent.(origin_request).(problem_right) = tInd ind inst' args')
    (type_shape : parent.(origin_request).(problem_type) = tSort S0)
    (own_shape : parent.(request_origin).(origin_type) = tSort S1)
    (declared : declared_inductive Σ ind md id)
    (instances : cmp_universe_instance (compare_universe Σ Conv) inst inst')
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
    (later_total : forall child lower, later child lower <> None) :
 try_compare_origin_inductive wfΣ hInj hNorm hComparison parent ind inst args inst' args' md id S0 S1 shape right_shape type_shape own_shape declared instances value nonproof supported later <> None.
Proof.
 unfold try_compare_origin_inductive. cbv beta iota zeta.
 lazymatch goal with
 | |- context [try_supported_telescope_result ?w ?g ?support
     (try_origin_prefix_comparator ?w0 ?p ?ownTel ?ownArgs ?ownWf ?ownTyped ?ownCover ?sup ?next)
     ?tel ?leftArgs ?rightArgs ?local ?hl ?hr ?cover] =>
   let answer := fresh "answer" in let computed := fresh "computed" in
   destruct (try_supported_telescope_result w g support
     (try_origin_prefix_comparator w0 p ownTel ownArgs ownWf ownTyped ownCover sup next)
     tel leftArgs rightArgs local hl hr cover) as [answer|] eqn:computed;
   [destruct answer; discriminate|exfalso;
    exact (try_origin_telescope_total w0 p ownTel ownArgs ownWf ownTyped ownCover sup next later_total
      tel leftArgs rightArgs local hl hr cover (fun _ member => member) computed)]
 end.
Qed.
End ArgumentHeads.

Section Heads.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
 (hInj : ∥ Property1 Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
 (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).
Lemma option_pair_check_progress {A B X : Type} (test : option (A * B))
 (yes : forall a b, test = Some (a,b) -> option X)
 (no : test = None -> option X) a b
 (checked : test = Some (a,b)) (progress : forall e, yes a b e <> None) :
 (match test as result return test = result -> option X with
 | Some (a,b) => yes a b | None => no end) eq_refl <> None.
Proof. destruct test as [[x y]|]; [injection checked as -> ->; apply progress|discriminate]. Qed.
Lemma singleton_case_dec_total {Γ ci p c brs}
 (data : TypingCertificates.irrelevant_case_data Σ Γ ci p c brs) :
 singleton_case_dec (Σ := Σ) ci p brs <> None.
Proof.
 assert (lookup : lookup_inductive Σ ci.(ci_ind) = Some (data.(TypingCertificates.ic_mdecl),data.(TypingCertificates.ic_idecl))).
 { pose proof data.(TypingCertificates.ic_declared) as declared.
   destruct wfΣ as [w]. unshelve eapply declared_inductive_to_gen in declared; tea.
   destruct declared as [declared found].
   unfold lookup_inductive, lookup_inductive_gen, lookup_minductive_gen.
   now rewrite declared, found. }
 unfold singleton_case_dec.
 eapply option_pair_check_progress; [exact lookup|intro found].
 destruct data as [md id cd br s declared relevance elimination hc hi ctors branches ht hw hl hr].
 cbn in *. subst brs.
 destruct id as [name indices sort ty typeSort kelim ctors0 projs rel].
 cbn in *. subst rel ctors0.
 destruct kelim as [[| |]|]; cbn in *; try discriminate.
 - specialize (elimination Sort.sProp). discriminate.
 - specialize (elimination Sort.type0). discriminate.
 - specialize (elimination Sort.sSProp). discriminate.
Qed.
(** Only singleton queries reached by this head search need a verdict. *)
Definition neutral_guard_queries_total (guards : typed_view_attempt (Σ := Σ)) Γ t : Prop :=
 forall ci p c brs, retained_guard_position (Σ := Σ) Γ t (tCase ci p c brs) ->
 forall (d : singleton_case_view (Σ := Σ) ci p brs)
   (left : ∥ typing Σ (singleton_guard_context Γ d) (singleton_guard_left d c) (tSort p.(psort)) ∥)
   (right : ∥ typing Σ (singleton_guard_context Γ d) (singleton_guard_right d) (tSort p.(psort)) ∥)
   (sorted : ∥ typing Σ (singleton_guard_context Γ d) (tSort p.(psort)) (tSort (Sort.super p.(psort))) ∥),
 guards _ _ _ _ _ left right sorted <> None.
Lemma neutral_guard_queries_lower guards Γ t u
 (located : forall q, retained_guard_position (Σ := Σ) Γ u q -> retained_guard_position (Σ := Σ) Γ t q)
 (complete : neutral_guard_queries_total guards Γ t) : neutral_guard_queries_total guards Γ u.
Proof. intros ci p c brs position. apply complete. exact (located _ position). Qed.
Lemma guarded_singleton_neutral_total (guards : typed_view_attempt (Σ := Σ))
 {Γ ci p c brs T}
 (guards_total : neutral_guard_queries_total guards Γ (tCase ci p c brs))
 (data : TypingCertificates.irrelevant_case_data Σ Γ ci p c brs)
 (typed : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
 (neutral : TypingCertificates.whne Σ Γ (tCase ci p c brs)) :
 guarded_singleton_neutral_using wfΣ hInj hNorm hComparison guards Γ (tCase ci p c brs) T typed <> None.
Proof.
 unfold guarded_singleton_neutral_using.
 destruct (singleton_case_dec ci p brs) as [d|] eqn:recognized;
   [|exfalso; exact (singleton_case_dec_total data recognized)].
 destruct (singleton_guard_typing wfΣ d typed) as [[left right] sorted].
 destruct (guards _ _ _ _ _ left right sorted) as [[equal|error unequal]|] eqn:compared.
 - exfalso.
   pose proof (singleton_contraction_certificate wfΣ hInj hNorm hComparison d typed equal).1 as [step].
   destruct wfΣ as [w], hInj as [inj], hNorm as [norm].
   exact (PCUICNormalComplete.deep_whnf_nostep w norm inj (TypingCertificates.dn_whnf_ne Σ Γ _ neutral) step).
 - discriminate.
 - exfalso. exact (guards_total _ _ _ _ (rgp_here Γ ci p c brs) d left right sorted compared).
Qed.
Lemma option_check_progress {A X : Type} (test : option A)
 (yes : forall a, test = Some a -> option X)
 (no : test = None -> option X) a
 (checked : test = Some a) (progress : forall e, yes a e <> None) :
 (match test as result return test = result -> option X with
 | Some a => yes a | None => no end) eq_refl <> None.
Proof. destruct test as [x|]; [injection checked as ->; apply progress|discriminate]. Qed.
Lemma option_none_check_progress {A X : Type} (test : option A)
 (yes : forall a, test = Some a -> option X)
 (no : test = None -> option X)
 (checked : test = None) (progress : forall e, no e <> None) :
 (match test as result return test = result -> option X with
 | Some a => yes a | None => no end) eq_refl <> None.
Proof. destruct test; [discriminate|apply progress]. Qed.
Lemma computational_fix_head_undef_total Γ ds idx
 (unfolding : unfold_fix ds idx = None) :
 computational_fix_head wfΣ hInj hNorm hComparison Γ (tFix ds idx) <> None.
Proof.
 unfold computational_fix_head.
 eapply (pair_check_progress _ _ (tFix ds idx) []); [change (decompose_app (mkApps (tFix ds idx) []) = (tFix ds idx, [])); apply decompose_app_mkApps; reflexivity|intro spine].
 eapply option_none_check_progress; [exact unfolding|intro unfolded].
 discriminate.
Qed.
Lemma computational_fix_head_short_total Γ ds idx args narg fn
 (unfolding : unfold_fix ds idx = Some (narg,fn))
 (missing : nth_error args narg = None) :
 computational_fix_head wfΣ hInj hNorm hComparison Γ (mkApps (tFix ds idx) args) <> None.
Proof.
 unfold computational_fix_head.
 eapply (pair_check_progress _ _ (tFix ds idx) args); [apply decompose_app_mkApps; reflexivity|intro spine].
 eapply option_pair_check_progress; [exact unfolding|intro unfolded].
 eapply option_none_check_progress; [exact missing|intro argument].
 discriminate.
Qed.
Lemma computational_fix_head_irrel_total Γ ds idx args narg fn a
 (unfolding : unfold_fix ds idx = Some (narg,fn))
 (selected : nth_error args narg = Some a)
 (irrelevant : a.(aa_sdom) = Sort.sSProp) :
 computational_fix_head wfΣ hInj hNorm hComparison Γ (mkApps (tFix ds idx) args) <> None.
Proof.
 unfold computational_fix_head.
 eapply (pair_check_progress _ _ (tFix ds idx) args); [apply decompose_app_mkApps; reflexivity|intro spine].
 eapply option_pair_check_progress; [exact unfolding|intro unfolded].
 eapply option_check_progress; [exact selected|intro argument].
 destruct a as [na sa sb A B arg]. cbn in *. subst sa. discriminate.
Qed.
Lemma retained_neutral_head_rel_total Γ i
 (found : option_map decl_body (nth_error Γ i) = Some None) :
 retained_neutral_head wfΣ hInj hNorm hComparison Γ (tRel i) <> None.
Proof.
 cbn [retained_neutral_head].
 eapply option_check_progress; [exact found|intro looked]. discriminate.
Qed.
Lemma retained_neutral_head_const_total Γ k inst decl
 (declared : declared_constant Σ k decl) (opaque : decl.(cst_body) = None) :
 retained_neutral_head wfΣ hInj hNorm hComparison Γ (tConst k inst) <> None.
Proof.
 assert (found : lookup_env Σ k = Some (ConstantDecl decl)).
 { destruct wfΣ as [w]. unshelve eapply declared_constant_to_gen in declared; tea. }
 cbn [retained_neutral_head].
 eapply option_check_progress; [exact found|intro looked].
 destruct decl as [ty body univs rel]. cbn in *. subst body. discriminate.
Qed.
Lemma retained_neutral_head_empty_total Γ ci p c brs md id
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (irrelevant : id.(ind_relevance) = Irrelevant) (empty : id.(ind_ctors) = []) (branches : brs = []) :
 retained_neutral_head wfΣ hInj hNorm hComparison Γ (tCase ci p c brs) <> None.
Proof.
 assert (found : lookup_inductive Σ ci.(ci_ind) = Some (md,id)).
 { destruct wfΣ as [w]. unshelve eapply declared_inductive_to_gen in declared; tea.
   destruct declared as [declared found]. unfold lookup_inductive, lookup_inductive_gen, lookup_minductive_gen.
   now rewrite declared, found. }
 cbn [retained_neutral_head].
 eapply option_pair_check_progress; [exact found|intro looked].
 destruct id as [name indices sort ty typeSort kelim ctors projs rel]. cbn in *. subst rel ctors brs. discriminate.
Qed.
Lemma retained_neutral_head_typed_total {Γ A} t (typed : ∥ typing Σ Γ t A ∥)
 (recognized : retained_neutral_head wfΣ hInj hNorm hComparison Γ t <> None) :
 retained_neutral_head_typed wfΣ hInj hNorm hComparison t typed <> None.
Proof. unfold retained_neutral_head_typed. destruct (retained_neutral_head wfΣ hInj hNorm hComparison Γ t); [discriminate|contradiction]. Qed.
Lemma retained_fix_head_typed_total {Γ A} t (typed : ∥ typing Σ Γ t A ∥)
 (recognized : computational_fix_head wfΣ hInj hNorm hComparison Γ t <> None) :
 retained_fix_head_typed wfΣ hInj hNorm hComparison t typed <> None.
Proof. unfold retained_fix_head_typed. destruct (computational_fix_head wfΣ hInj hNorm hComparison Γ t); [discriminate|contradiction]. Qed.
Lemma guarded_neutral_body_fix_total (guards : typed_view_attempt (Σ := Σ)) Γ t later T typed
 (recognized : computational_fix_head wfΣ hInj hNorm hComparison Γ t <> None) :
 guarded_neutral_body_using wfΣ hInj hNorm hComparison guards Γ t later T typed <> None.
Proof.
 unfold guarded_neutral_body_using.
 destruct (retained_neutral_head_typed wfΣ hInj hNorm hComparison t typed); [discriminate|].
 destruct (retained_fix_head_typed wfΣ hInj hNorm hComparison t typed) eqn:result; [discriminate|].
 exfalso. exact (retained_fix_head_typed_total t typed recognized result).
Qed.
Lemma head_declared_inductive_lookup ind md id (declared : declared_inductive Σ ind md id) :
 lookup_inductive Σ ind = Some (md,id).
Proof.
 destruct wfΣ as [w]. unshelve eapply declared_inductive_to_gen in declared; tea.
 destruct declared as [declared found]. unfold lookup_inductive, lookup_inductive_gen, lookup_minductive_gen.
 now rewrite declared, found.
Qed.
Lemma guarded_fix_neutral_stuck_total Γ ds idx args narg fn a
 (later : forall u, size u < size (mkApps (tFix ds idx) args) -> guarded_neutral_result (Σ := Σ) Γ u)
 (later_total : forall smaller T typed, later a.(aa_arg) smaller T typed <> None)
 T (typed : ∥ typing Σ Γ (mkApps (tFix ds idx) args) T ∥)
 (unfolding : unfold_fix ds idx = Some (narg,fn))
 (selected : nth_error args narg = Some a)
 (neutral : TypingCertificates.whne Σ Γ a.(aa_arg)) :
 guarded_fix_neutral Γ (mkApps (tFix ds idx) args) later T typed <> None.
Proof.
 unfold guarded_fix_neutral.
 eapply (pair_check_progress _ _ (tFix ds idx) args); [apply decompose_app_mkApps; reflexivity|intro spine].
 eapply option_pair_check_progress; [exact unfolding|intro unfolded].
 eapply option_check_progress; [exact selected|intro argument].
 destruct (later a.(aa_arg) _ _ _) eqn:result; [discriminate|].
 exfalso. eapply later_total; exact result.
Qed.
Lemma irrelevant_annotation {Γ ds idx args narg a T Targ}
 (typed : typing Σ Γ (mkApps (tFix ds idx) args) T)
 (selected : nth_error args narg = Some a)
 (inferred : typing Σ Γ a.(aa_arg) Targ)
 (irrelevant : is_irrelevant typing Σ Γ Targ) : a.(aa_sdom) = Sort.sSProp.
Proof.
 destruct (ComputationalSoundness.annotated_mkApps_argument typed selected) as [argument sorted].
 destruct irrelevant as [s [sortedT relevance]].
 destruct wfΣ as [w], hNorm as [norm], hInj as [inj].
 pose proof (PCUICNormalComplete.chain_sort_indices w norm inj
   (typing_unique w Γ _ _ _ inferred argument) sortedT sorted) as sorts.
 destruct s, a.(aa_sdom); cbn in sorts; try contradiction; try reflexivity; cbv in relevance; discriminate.
Qed.
Lemma guarded_neutral_body_missing_total (guards : typed_view_attempt (Σ := Σ))
 Γ t (guards_total : neutral_guard_queries_total guards Γ t)
 (later : forall u, size u < size t -> guarded_neutral_result (Σ := Σ) Γ u)
 (later_total : forall u smaller T typed, neutral_guard_queries_total guards Γ u -> TypingCertificates.whne Σ Γ u -> later u smaller T typed <> None)
 T (typed : ∥ typing Σ Γ t T ∥) (normal : TypingCertificates.whne Σ Γ t)
 (ordinary_missing : retained_neutral_head_typed wfΣ hInj hNorm hComparison t typed = None) :
 guarded_neutral_body_using wfΣ hInj hNorm hComparison guards Γ t later T typed <> None.
Proof.
 unfold TypingCertificates.whne in normal. depelim normal.
 - exfalso. eapply retained_neutral_head_typed_total; [eapply retained_neutral_head_rel_total; eassumption|exact ordinary_missing].
 - exfalso. eapply retained_neutral_head_typed_total; [eapply retained_neutral_head_const_total; eassumption|exact ordinary_missing].
 - unfold guarded_neutral_body_using. rewrite ordinary_missing.
   destruct (retained_fix_head_typed wfΣ hInj hNorm hComparison _ typed); [discriminate|].
   destruct (guarded_singleton_neutral_using wfΣ hInj hNorm hComparison guards Γ _ T typed); [discriminate|].
   destruct (guarded_fix_neutral Γ _ later T typed); [discriminate|].
   eapply boolean_false_check_progress; [eassumption|intro nonfix].
   destruct (later f _ _ _) eqn:recognized; [discriminate|].
   exfalso. eapply later_total; [|exact normal|exact recognized].
   eapply neutral_guard_queries_lower; [|exact guards_total].
   intros q position. eapply rgp_app; eassumption.
 - unfold guarded_neutral_body_using. rewrite ordinary_missing.
   destruct (retained_fix_head_typed wfΣ hInj hNorm hComparison _ typed); [discriminate|].
   destruct (guarded_singleton_neutral_using wfΣ hInj hNorm hComparison guards Γ _ T typed); [discriminate|].
   destruct (guarded_fix_neutral Γ _ later T typed); [discriminate|].
   eapply option_pair_check_progress; [eapply head_declared_inductive_lookup; eassumption|intro found].
   destruct idecl as [name indices sort ty typeSort kelim ctors projs rel]. cbn in *. subst rel.
   destruct (later c _ _ _) eqn:recognized; [discriminate|].
   exfalso. eapply later_total; [|exact normal|exact recognized].
   eapply neutral_guard_queries_lower; [|exact guards_total].
   intros q position. eapply rgp_case; [exact d|reflexivity|exact position].
 - assert (neutral : TypingCertificates.whne Σ Γ (tCase ci p c brs)) by (econstructor; eassumption).
   unfold guarded_neutral_body_using. rewrite ordinary_missing.
   destruct (retained_fix_head_typed wfΣ hInj hNorm hComparison _ typed); [discriminate|].
   destruct (guarded_singleton_neutral_using wfΣ hInj hNorm hComparison guards Γ _ T typed) eqn:result; [discriminate|].
   exfalso. eapply guarded_singleton_neutral_total; eassumption.
 - exfalso. eapply retained_neutral_head_typed_total;
     [eapply retained_neutral_head_empty_total; eassumption|exact ordinary_missing].
 - unfold guarded_neutral_body_using. rewrite ordinary_missing.
   destruct (retained_fix_head_typed wfΣ hInj hNorm hComparison _ typed); [discriminate|].
   destruct (guarded_singleton_neutral_using wfΣ hInj hNorm hComparison guards Γ _ T typed); [discriminate|].
   destruct (guarded_fix_neutral Γ _ later T typed); [discriminate|].
   destruct (later c _ _ _) eqn:recognized; [discriminate|].
   exfalso. eapply later_total; [|exact normal|exact recognized].
   eapply neutral_guard_queries_lower; [|exact guards_total].
   intros q position. now apply rgp_proj.
 - apply guarded_neutral_body_fix_total. now apply computational_fix_head_undef_total.
 - apply guarded_neutral_body_fix_total. eapply computational_fix_head_short_total; [eassumption|].
   rewrite nth_error_map in e0. destruct (nth_error args narg); [discriminate|reflexivity].
 - destruct (nth_error args narg) as [annot|] eqn:selected.
   2: { rewrite nth_error_map, selected in e0. discriminate. }
   rewrite nth_error_map, selected in e0. cbn in e0. injection e0 as <-.
   unfold guarded_neutral_body_using. rewrite ordinary_missing.
   destruct (retained_fix_head_typed wfΣ hInj hNorm hComparison _ typed) eqn:rawFix; [discriminate|].
   assert (relevant : isSortRel annot.(aa_sdom) Relevant).
   { destruct annot.(aa_sdom) eqn:sort; try reflexivity.
     exfalso. eapply retained_fix_head_typed_total; [|exact rawFix].
     eapply computational_fix_head_irrel_total; eassumption. }
   destruct (guarded_singleton_neutral_using wfΣ hInj hNorm hComparison guards Γ _ T typed); [discriminate|].
   destruct (guarded_fix_neutral Γ _ later T typed) eqn:result; [discriminate|].
   exfalso. eapply guarded_fix_neutral_stuck_total; [|eassumption|eassumption|eassumption|exact result].
   intros lower U typedU. eapply later_total; [|exact normal].
   eapply neutral_guard_queries_lower; [|exact guards_total].
   intros q position. eapply rgp_fix; [apply decompose_app_mkApps; reflexivity|exact e|exact selected| |exact position].
   destruct typed as [typed].
   destruct (ComputationalSoundness.annotated_mkApps_argument typed selected) as [argument sorted].
   exact (sq (argument, existT _ annot.(aa_sdom) (sorted, relevant))).
 - apply guarded_neutral_body_fix_total. eapply computational_fix_head_irrel_total; [eassumption|eassumption|].
   destruct typed as [typed]. eapply irrelevant_annotation; eassumption.
Qed.
Lemma guarded_neutral_body_total (guards : typed_view_attempt (Σ := Σ))
 Γ t (guards_total : neutral_guard_queries_total guards Γ t)
 (later : forall u, size u < size t -> guarded_neutral_result (Σ := Σ) Γ u)
 (later_total : forall u smaller T typed, neutral_guard_queries_total guards Γ u -> TypingCertificates.whne Σ Γ u -> later u smaller T typed <> None)
 T (typed : ∥ typing Σ Γ t T ∥) (normal : TypingCertificates.whne Σ Γ t) :
 guarded_neutral_body_using wfΣ hInj hNorm hComparison guards Γ t later T typed <> None.
Proof.
 destruct (retained_neutral_head_typed wfΣ hInj hNorm hComparison t typed) eqn:recognized.
 - unfold guarded_neutral_body_using. rewrite recognized. discriminate.
 - eapply guarded_neutral_body_missing_total; eassumption.
Qed.
Lemma guarded_neutral_fix_progress (guards : typed_view_attempt (Σ := Σ))
 Γ t (accessible : Acc (ltof term size) t) :
 neutral_guard_queries_total guards Γ t -> forall T (typed : ∥ typing Σ Γ t T ∥), TypingCertificates.whne Σ Γ t ->
 @Fix_F term (ltof term size) (guarded_neutral_result Γ)
   (guarded_neutral_body_using wfΣ hInj hNorm hComparison guards Γ) t accessible T typed <> None.
Proof.
 revert t accessible. fix IH 2.
 intros t [accessible] guards_total T typed neutral. cbn [Fix_F].
 eapply guarded_neutral_body_total; [exact guards_total| |exact neutral].
 intros u lower U typedU guardsU neutralU. eapply (IH u (accessible u lower)); eassumption.
Qed.
Theorem guarded_neutral_head_total (guards : typed_view_attempt (Σ := Σ))
 {Γ t T} (guards_total : neutral_guard_queries_total guards Γ t) (typed : ∥ typing Σ Γ t T ∥)
 (neutral : TypingCertificates.whne Σ Γ t) :
 guarded_neutral_head_typed_using wfΣ hInj hNorm hComparison guards t typed <> None.
Proof.
 unfold guarded_neutral_head_typed_using.
 destruct (retained_neutral_head_typed wfΣ hInj hNorm hComparison t typed); [discriminate|].
 eapply guarded_neutral_fix_progress; eassumption.
Qed.
Lemma retained_cofix_head_total Γ ds idx args :
 retained_cofix_head (Σ := Σ) Γ (mkApps (tCoFix ds idx) args) <> None.
Proof.
 unfold retained_cofix_head.
 eapply (pair_check_progress _ _ (tCoFix ds idx) args); [apply decompose_app_mkApps; reflexivity|intro spine].
 discriminate.
Qed.
Lemma retained_whnf_value_total {Γ t T} (typed : ∥ typing Σ Γ t T ∥)
 (value : match t with tSort _ | tProd _ _ _ _ _ | tLambda _ _ _ _ _ _ |
   tInd _ _ _ | tConstruct _ _ _ _ | tCoFix _ _ => True | _ => False end) :
 retained_whnf_head wfΣ hInj hNorm hComparison Γ t typed <> None.
Proof.
 unfold retained_whnf_head.
 destruct (retained_cofix_head Γ t); [discriminate|].
 destruct (retained_fix_head_typed wfΣ hInj hNorm hComparison t typed); [discriminate|].
 destruct (retained_neutral_head_typed wfΣ hInj hNorm hComparison t typed); [discriminate|].
 destruct t; try contradiction; discriminate.
Qed.
Theorem guarded_whnf_head_total (guards : typed_view_attempt (Σ := Σ))
 {Γ t T} (guards_total : neutral_guard_queries_total guards Γ t) (typed : ∥ typing Σ Γ t T ∥)
 (normal : TypingCertificates.whnf Σ Γ t) :
 guarded_whnf_head_using wfΣ hInj hNorm hComparison guards Γ t typed <> None.
Proof.
 unfold guarded_whnf_head_using.
 destruct (retained_whnf_head wfΣ hInj hNorm hComparison Γ t typed) eqn:raw; [discriminate|].
 unfold TypingCertificates.whnf in normal. depelim normal.
 all: try solve [exfalso; exact (retained_whnf_value_total typed I raw)].
 - destruct (guarded_neutral_head_typed_using wfΣ hInj hNorm hComparison guards t typed) eqn:recognized; [discriminate|].
   exfalso. eapply guarded_neutral_head_total; eassumption.
 - unfold retained_whnf_head in raw.
 destruct (retained_cofix_head Γ (mkApps (tCoFix mfix idx) args)) eqn:recognized; [discriminate raw|].
 exfalso. exact (retained_cofix_head_total Γ mfix idx args recognized).
Qed.
Theorem guarded_opaque_head_total (guards : typed_view_attempt (Σ := Σ))
 {Γ t T} (guards_total : neutral_guard_queries_total guards Γ t) (typed : ∥ typing Σ Γ t T ∥)
 (opaque : declarative_opaque_head Σ Γ t) :
 guarded_opaque_head_using wfΣ hInj hNorm hComparison guards t typed <> None.
Proof.
 unfold guarded_opaque_head_using.
 destruct (retained_opaque_head_typed wfΣ hInj hNorm hComparison t typed) eqn:raw; [discriminate|].
 destruct opaque as [t neutral|ds idx args].
 - destruct (guarded_neutral_head_typed_using wfΣ hInj hNorm hComparison guards t typed) eqn:recognized; [discriminate|].
   exfalso. eapply guarded_neutral_head_total; eassumption.
 - exfalso. revert raw. unfold retained_opaque_head_typed.
   eapply (pair_check_progress _ _ (tCoFix ds idx) args); [apply decompose_app_mkApps; reflexivity|intro spine].
   discriminate.
Qed.
Lemma decide_positive_ind_total Γ ind inst args md id
 (declared : declared_inductive Σ ind md id)
 (nonrecord : eta_record id = false)
 (relevant : isSortRel (id.(ind_sort)@[inst]) Relevant) :
 decide_positive_type (Σ := Σ) Γ (tInd ind inst args) <> None.
Proof.
 unfold decide_positive_type.
 eapply option_pair_check_progress; [eapply head_declared_inductive_lookup; exact declared|intro found].
 eapply boolean_false_check_progress; [exact nonrecord|intro recordCheck].
 eapply boolean_check_progress; [rewrite relevant; apply eqb_refl|intro relevanceCheck].
 discriminate.
Qed.
Theorem decide_positive_type_using_total (guards : typed_view_attempt (Σ := Σ))
 {Γ A s} (guards_total : neutral_guard_queries_total guards Γ A) (sorted : ∥ typing Σ Γ A (tSort s) ∥)
 (positive : declarative_positive_type Σ Γ A) :
 decide_positive_type_typed_using wfΣ hInj hNorm hComparison guards sorted <> None.
Proof.
 destruct positive as [s0|ind inst args md id declared nonrecord relevant|A s0 neutral ownSort relevant].
 - unfold decide_positive_type_typed_using, decide_positive_type_typed. cbn [decide_positive_type]. discriminate.
 - assert (raw : decide_positive_type (Σ := Σ) Γ (tInd ind inst args) <> None)
     by (eapply decide_positive_ind_total; eassumption).
   unfold decide_positive_type_typed_using, decide_positive_type_typed.
   destruct (decide_positive_type Γ (tInd ind inst args)); [discriminate|contradiction].
 - assert (nonproof : Sort.is_sprop s = false).
   { destruct wfΣ as [w], hNorm as [norm], hInj as [inj], sorted as [sorted].
     pose proof (PCUICNormalComplete.sort_of_type_unique w norm inj ownSort sorted) as sorts.
     destruct s0, s; cbn in sorts; try contradiction; try reflexivity;
       cbv in relevant; discriminate. }
   unfold decide_positive_type_typed_using.
   destruct (decide_positive_type_typed wfΣ hInj hNorm hComparison sorted); [discriminate|].
   eapply boolean_false_check_progress; [exact nonproof|intro relevantSort].
   destruct (guarded_neutral_head_typed_using wfΣ hInj hNorm hComparison guards A sorted) eqn:recognized; [discriminate|].
   exfalso. eapply guarded_neutral_head_total; eassumption.
Qed.
Lemma kind_check_progress {X : Type} (kind : comparison_request_kind)
 (value : kind = CompareValue -> option X) (neutral : kind = CompareNeutral -> option X)
 (value_total : forall e, value e <> None) (neutral_total : forall e, neutral e <> None) :
 (match kind as actual return kind = actual -> option X with
 | CompareValue => value | CompareNeutral => neutral end) eq_refl <> None.
Proof. destruct kind; [apply value_total|apply neutral_total]. Qed.
Lemma try_origin_neutral_frame_total (guards : typed_view_attempt (Σ := Σ))
 (parent : origin_view_problem (Σ := Σ)) (supported : origin_forest_supported parent)
 (evidence : origin_neutral_frame parent)
 (left_guards : neutral_guard_queries_total guards parent.(origin_request).(problem_context) parent.(origin_request).(problem_left))
 (right_guards : neutral_guard_queries_total guards parent.(origin_request).(problem_context) parent.(origin_request).(problem_right))
 (own_guards : neutral_guard_queries_total guards parent.(request_origin).(origin_context) parent.(origin_request).(problem_right))
 (type_guards : neutral_guard_queries_total guards parent.(origin_request).(problem_context) parent.(origin_request).(problem_type))
 (own_type_guards : neutral_guard_queries_total guards parent.(request_origin).(origin_context) parent.(request_origin).(origin_type)) :
 try_origin_neutral_frame wfΣ hInj hNorm hComparison guards parent supported <> None.
Proof.
 unfold try_origin_neutral_frame.
 eapply boolean_false_check_progress; [exact (origin_frame_nonproof parent evidence)|intro nonproof].
 apply kind_check_progress.
 - intro value.
   destruct (decide_positive_type_typed_using wfΣ hInj hNorm hComparison guards parent.(origin_request).(problem_type_sorted)) eqn:positive.
   2: { exfalso. pose proof ((origin_frame_positive parent evidence) value) as [known]. exact (decide_positive_type_using_total guards type_guards _ known positive). }
   destruct (decide_positive_type_typed_using wfΣ hInj hNorm hComparison guards parent.(request_origin).(origin_type_sorted)) eqn:ownPositive.
   2: { exfalso. pose proof ((origin_frame_own_positive parent evidence) value) as [known]. exact (decide_positive_type_using_total guards own_type_guards _ known ownPositive). }
   destruct (guarded_neutral_head_typed_using wfΣ hInj hNorm hComparison guards _ parent.(origin_request).(problem_left_typed)) eqn:left.
   2: { exfalso. pose proof (origin_frame_left parent evidence) as [known]. exact (guarded_neutral_head_total guards left_guards _ known left). }
   destruct (guarded_neutral_head_typed_using wfΣ hInj hNorm hComparison guards _ parent.(request_origin).(origin_right_typed)) eqn:ownRight.
   2: { exfalso. pose proof (origin_frame_own_right parent evidence) as [known]. exact (guarded_neutral_head_total guards own_guards _ known ownRight). }
   destruct (guarded_neutral_head_typed_using wfΣ hInj hNorm hComparison guards _ parent.(origin_request).(problem_right_typed)) eqn:right.
   2: { exfalso. pose proof ((origin_frame_common_right parent evidence) value) as [known]. exact (guarded_neutral_head_total guards right_guards _ known right). }
   discriminate.
 - intro neutral. discriminate.
Qed.
Lemma cached_guard_attempt_preserves (query : view_problem (Σ := Σ)) answer otherwise
 Γ t u A s ht hu hs (known : otherwise Γ t u A s ht hu hs <> None) :
 cached_guard_attempt query answer otherwise Γ t u A s ht hu hs <> None.
Proof.
 unfold cached_guard_attempt.
 repeat match goal with |- context [Classes.eq_dec ?left ?right] =>
   destruct (Classes.eq_dec left right); try exact known end.
 destruct answer; discriminate.
Qed.
Lemma cached_guard_attempt_at_query (query : view_problem (Σ := Σ)) answer otherwise
 s ht hu hs :
 cached_guard_attempt query answer otherwise
   query.(problem_context) query.(problem_left) query.(problem_right) query.(problem_type) s ht hu hs <> None.
Proof.
 unfold cached_guard_attempt.
 repeat match goal with |- context [Classes.eq_dec ?left ?right] =>
   destruct (Classes.eq_dec left right); try contradiction end.
 destruct answer; discriminate.
Qed.
Lemma cached_guard_queries_preserved query answer otherwise Γ t
 (complete : neutral_guard_queries_total otherwise Γ t) :
 neutral_guard_queries_total (cached_guard_attempt query answer otherwise) Γ t.
Proof.
 intros ci p c brs position d left right sorted. apply cached_guard_attempt_preserves.
 exact (complete ci p c brs position d left right sorted).
Qed.
Lemma try_inspect_origin_left_guard_total (otherwise : typed_view_attempt (Σ := Σ))
 (parent : origin_view_problem (Σ := Σ))
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (supported : origin_forest_supported parent)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (later_total : forall child lower, later child lower <> None)
 (found : find_retained_guard_query wfΣ
   parent.(origin_request).(problem_context) parent.(origin_request).(problem_left)
   parent.(origin_request).(problem_type) parent.(origin_request).(problem_left_typed) <> None) :
 try_inspect_origin_left_guard wfΣ hInj hNorm hComparison otherwise parent later supported nonproof <> None.
Proof.
 unfold try_inspect_origin_left_guard.
 destruct (find_retained_guard_query wfΣ _ _ _ _) as [query|] eqn:located; [|contradiction].
 cbv beta iota zeta.
 repeat (cbv beta iota zeta; first
 [ lazymatch goal with |- context [otherwise ?g ?l ?r ?a ?s ?hl ?hr ?ha] =>
     let result := fresh "result" in destruct (otherwise g l r a s hl hr ha) as [result|] end
 | lazymatch goal with |- context [later ?child ?lower] =>
     let result := fresh "result" in let computed := fresh "computed" in
     destruct (later child lower) as [result|] eqn:computed;
     [|exfalso; exact (later_total child lower computed)] end
 | progress cbn [option_map]
 | lazymatch goal with |- context [match ?result with _ => _ end] => destruct result end
 ]); discriminate.
Qed.
Lemma try_inspect_origin_right_guard_total (otherwise : typed_view_attempt (Σ := Σ))
 (parent : origin_view_problem (Σ := Σ))
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (supported : origin_forest_supported parent)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (later_total : forall child lower, later child lower <> None)
 (found : find_retained_guard_query wfΣ
   parent.(request_origin).(origin_context) parent.(origin_request).(problem_right)
   parent.(request_origin).(origin_type) parent.(request_origin).(origin_right_typed) <> None) :
 try_inspect_origin_right_guard wfΣ hInj hNorm hComparison otherwise parent later supported nonproof <> None.
Proof.
 unfold try_inspect_origin_right_guard.
 destruct (find_retained_guard_query wfΣ _ _ _ _) as [query|] eqn:located; [|contradiction].
 cbv beta iota zeta.
 repeat (cbv beta iota zeta; first
 [ lazymatch goal with |- context [otherwise ?g ?l ?r ?a ?s ?hl ?hr ?ha] =>
     let result := fresh "result" in destruct (otherwise g l r a s hl hr ha) as [result|] end
 | lazymatch goal with |- context [later ?child ?lower] =>
     let result := fresh "result" in let computed := fresh "computed" in
     destruct (later child lower) as [result|] eqn:computed;
     [|exfalso; exact (later_total child lower computed)] end
 | progress cbn [option_map]
 | lazymatch goal with |- context [match ?result with _ => _ end] => destruct result end
 ]); discriminate.
Qed.
End Heads.
