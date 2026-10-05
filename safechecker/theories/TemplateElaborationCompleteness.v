(* Distributed under the terms of the MIT license. *)
(** * Conversion agreement for executable annotation recovery

    The reference judgment is [annotation_derivation]. Its reconstructions
    need not have identical annotations or inferred types: casts can change
    the assigned type, and product exposure can choose convertible caches.
    These lemmas compare reconstructions using PCUIC conversion. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping
  PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique
  PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICConversionChain
  PCUICConversionBoundary PCUICWfUniverses PCUICEquality PCUICGlobalEnv PCUICCtxInst.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate
  PCUICNormalComplete.
From MetaRocq.SafeChecker Require Import TemplateBidirectional
  TemplateAnnotationSearch TemplateAnnotationCompleteness TemplateMetadataCompleteness
  PCUICSafeConversionView.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section AssignmentAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

(** The principal reader succeeds and its result is convertible to any
    assigned type. In particular this covers the cast-removal rule. *)
Lemma principal_type_conversion {Γ t A} (typed : typing Σ Γ t A) :
  {P & (principal_type Σ Γ t = Some P) *
    {s & cumulSpec0 typing Σ Γ Conv A P (tSort s)}}.
Proof.
  destruct (principal_type_complete wfΣ typed) as [P [found principal]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [s sorted].
  exists P. split; [exact found|]. exists s.
  exact (chain_conversion_at_sort wfΣ
    (typing_unique wfΣ Γ t A P typed principal) sorted).
Qed.

(** A second reconstruction's assigned type agrees with the reference
    assigned type whenever their subjects agree. *)
Lemma reconstructed_type_conversion {Γ t t' A A'}
    (subjects : cumulSpec0 typing Σ Γ Conv t t' A)
    (assigned : typing Σ Γ t' A') :
  {s & cumulSpec0 typing Σ Γ Conv A A' (tSort s)}.
Proof.
  pose proof (endpoints := cumul_typing wfΣ Γ Conv t t' A subjects).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) endpoints.1) as [s sorted].
  exists s. exact (chain_conversion_at_sort wfΣ
    (typing_unique wfΣ Γ t' A A' endpoints.2 assigned) sorted).
Qed.

Lemma reconstructed_subject_retype {Γ t t' A B}
    (subjects : cumulSpec0 typing Σ Γ Conv t t' A)
    (assigned : typing Σ Γ t B) : cumulSpec0 typing Σ Γ Conv t t' B.
Proof.
  pose proof (old_assigned := (cumul_typing wfΣ Γ Conv t t' A subjects).1).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) old_assigned) as [s sorted].
  pose proof (types := chain_conversion_at_sort wfΣ
    (typing_unique wfΣ Γ t A B old_assigned assigned) sorted).
  eapply cumul_Cumul; [exact subjects| |exact types].
  exact (cumul_typing wfΣ Γ Conv A B (tSort s) types).2.
Qed.
End AssignmentAgreement.

Section ApplicationAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ).

(** Product injectivity recovers every cache comparison needed by application
    congruence from the two typings of the reconstructed function. *)
Lemma reconstructed_application_conversion
    {Γ na na' sA sA' sB sB' A A' B B' f f' a a'}
    (heads : cumulSpec0 typing Σ Γ Conv f f' (tProd na sA sB A B))
    (arguments : cumulSpec0 typing Σ Γ Conv a a' A)
    (new_head : typing Σ Γ f' (tProd na' sA' sB' A' B')) :
  cumulSpec0 typing Σ Γ Conv
    (tApp na sA sB A B f a) (tApp na' sA' sB' A' B' f' a') (subst0 [a] B).
Proof.
  pose proof (old_head := (cumul_typing wfΣ Γ Conv f f'
    (tProd na sA sB A B) heads).1).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) old_head) as [s old_product].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) new_head) as [s' new_product].
  destruct (reconstructed_type_conversion wfΣ heads new_head) as [r products].
  destruct (property1_product_injective hInj Γ na na' sA sA' sB sB' A A' B B'
    s s' r old_product new_product products)
    as [names [domains [wf_domains [codomains [wf_codomains [domain_types codomain_types]]]]]].
  eapply cumul_App; try eassumption.
  exact (annotated_prod_decl old_product).
Qed.
End ApplicationAgreement.

Section ContextAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

(** A related domain extends context conversion. The right-hand typing
    decoration is obtained from conversion itself. *)
Lemma reconstruction_context_assumption {Γ Γ' na na' s s' A A'}
    (contexts : conv_ctx Σ Γ Γ') (names : eq_binder_annot na na')
    (sorts : compare_sort Σ Conv s s')
    (domains : cumulSpec0 typing Σ Γ Conv A A' (tSort s)) :
  conv_ctx Σ (Γ ,, vass na s A) (Γ' ,, vass na' s' A').
Proof.
  constructor; [exact contexts|].
  apply all_decls_alpha_vass; [exact names|exact sorts|].
  split; [exact domains|exact (cumul_typing wfΣ Γ Conv A A' (tSort s) domains).2].
Qed.

Lemma reconstruction_context_definition {Γ Γ' na na' s s' b b' A A'}
    (contexts : conv_ctx Σ Γ Γ') (names : eq_binder_annot na na')
    (sorts : compare_sort Σ Conv s s')
    (values : cumulSpec0 typing Σ Γ Conv b b' A)
    (domains : cumulSpec0 typing Σ Γ Conv A A' (tSort s)) :
  conv_ctx Σ (Γ ,, vdef na s b A) (Γ' ,, vdef na' s' b' A').
Proof.
  constructor; [exact contexts|].
  apply all_decls_alpha_vdef; [exact names|exact sorts| |].
  - split; [exact values|exact (cumul_typing wfΣ Γ Conv b b' A values).2].
  - split; [exact domains|exact (cumul_typing wfΣ Γ Conv A A' (tSort s) domains).2].
Qed.
End ContextAgreement.

Section BinderAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

(** The two reconstructed domains determine convertible binder sorts and
    therefore the same relevance. *)
Lemma reconstructed_domain_sort {Γ A A' s s'}
    (domains : cumulSpec0 typing Σ Γ Conv A A' (tSort s))
    (sorted : typing Σ Γ A' (tSort s')) : compare_sort Σ Conv s s'.
Proof.
  exact (sort_of_type_unique wfΣ hNorm hInj
    (cumul_typing wfΣ Γ Conv A A' (tSort s) domains).2 sorted).
Qed.

Lemma reconstructed_domain_relevance {Γ A A' s s' r}
    (domains : cumulSpec0 typing Σ Γ Conv A A' (tSort s))
    (sorted : typing Σ Γ A' (tSort s')) (relevance : isSortRel s r) :
  isSortRel s' r.
Proof.
  change (relevance_of_sort s' = r).
  change (relevance_of_sort s = r) in relevance.
  rw -(PCUICConversionBoundary.compare_sort_relevance
    (reconstructed_domain_sort domains sorted)). exact relevance.
Qed.

(** Body agreement supplies the comparison of the stored codomain. Thus
    lambda reconstruction requires no separate codomain agreement hypothesis. *)
Lemma reconstructed_lambda_conversion
    {Γ na sA sA' sB sB' A A' B B' b b'}
    (old_domain : typing Σ Γ A (tSort sA))
    (new_domain : typing Σ Γ A' (tSort sA'))
    (relevance : isSortRel sA na.(binder_relevance))
    (domains : cumulSpec0 typing Σ Γ Conv A A' (tSort sA))
    (old_codom : typing Σ (Γ ,, vass na sA A) B (tSort sB))
    (new_codom : typing Σ (Γ ,, vass na sA' A') B' (tSort sB'))
    (bodies : cumulSpec0 typing Σ (Γ ,, vass na sA A) Conv b b' B)
    (new_body : typing Σ (Γ ,, vass na sA' A') b' B') :
  cumulSpec0 typing Σ Γ Conv
    (tLambda na sA sB A B b) (tLambda na sA' sB' A' B' b')
    (tProd na sA sB A B).
Proof.
  pose proof (sorts := reconstructed_domain_sort domains new_domain).
  pose proof (old_decl := recovered_assumption old_domain relevance).
  pose proof (wfΓ := typing_wf_local old_domain).
  pose proof (wf_old := localenv_cons_abs wfΓ old_decl).
  pose proof (contexts := reconstruction_context_assumption wfΣ
    (cumul_ctx_pb_refl wfΓ) (eq_binder_annot_refl na) sorts domains).
  pose proof (new_body_old := context_conversion_typing (wfΣ := wfΣ) contexts wf_old new_body).
  pose proof (new_codom_old := context_conversion_typing (wfΣ := wfΣ) contexts wf_old new_codom).
  pose proof (codomains := chain_conversion_at_sort wfΣ
    (typing_unique wfΣ _ b' B B'
      (cumul_typing wfΣ _ Conv b b' B bodies).2 new_body_old) old_codom).
  pose proof (codom_sorts := reconstructed_domain_sort codomains new_codom_old).
  eapply cumul_Lambda; try eassumption; try reflexivity.
  - exact (typing_wf_sort wfΣ new_domain).
  - exact (typing_wf_sort wfΣ new_codom).
Qed.
End BinderAgreement.

Section SearchAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hApp : Property2App Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat).

Lemma expose_product_retains_subject {Γ raw}
    (inferred : inferred_term (Σ := Σ) Γ raw) (result : product_term (Σ := Σ) Γ raw)
    (found : expose_product wfΣ hInj normalize head_fuel inferred = Some result) :
  result.π1 = inferred.π1.
Proof.
  destruct inferred as [t [A [typed readback]]].
  unfold expose_product in found.
  destruct (certified_type_head wfΣ normalize head_fuel typed) as [X red].
  destruct X; try discriminate found.
  injection found as same. subst result. reflexivity.
Qed.

(** Sorting a convertible reconstruction succeeds, preserving subject
    agreement and comparing the chosen universe with the reference one. *)
Theorem expose_reconstructed_sort {Γ raw t s}
    (inferred : inferred_term (Σ := Σ) Γ raw)
    (subjects : cumulSpec0 typing Σ Γ Conv t inferred.π1 (tSort s)) :
  {result & (expose_sort wfΣ hInj normalize head_fuel inferred = Some result) *
    (cumulSpec0 typing Σ Γ Conv t result.π1 (tSort s) *
      compare_sort Σ Conv s result.π2.π1)}.
Proof.
  destruct (expose_sort_complete wfΣ hInj normalize head_fuel inferred
    (cumul_typing wfΣ Γ Conv t inferred.π1 (tSort s) subjects).2)
    as [result [success same]].
  exists result. split; [exact success|].
  assert (agreement : cumulSpec0 typing Σ Γ Conv t result.π1 (tSort s)).
  { now rw same. }
  split; [exact agreement|].
  exact (sort_of_type_unique wfΣ hNorm hInj
    (cumul_typing wfΣ Γ Conv t result.π1 (tSort s) agreement).2 result.π2.π2.1).
Qed.

(** Checking a convertible reconstruction succeeds and keeps the comparison
    with the reference subject, rather than requiring identical output syntax. *)
Theorem check_reconstructed_term {Γ raw t A s}
    (expected : typing Σ Γ A (tSort s))
    (inferred : inferred_term (Σ := Σ) Γ raw)
    (subjects : cumulSpec0 typing Σ Γ Conv t inferred.π1 A) :
  {result & (check_inferred wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      expected inferred = Some result) * cumulSpec0 typing Σ Γ Conv t result.π1 A}.
Proof.
  destruct (check_inferred_complete wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
    expected inferred (cumul_typing wfΣ Γ Conv t inferred.π1 A subjects).2)
    as [result [success same]].
  exists result. split; [exact success|]. now rw same.
Qed.

(** Cast checking uses the recovered annotation as the expected type. The
    reference subject can still be compared at its original assigned type. *)
Theorem check_reconstructed_cast {Γ raw t A A' s s'}
    (expected : typing Σ Γ A' (tSort s'))
    (types : cumulSpec0 typing Σ Γ Conv A A' (tSort s))
    (inferred : inferred_term (Σ := Σ) Γ raw)
    (subjects : cumulSpec0 typing Σ Γ Conv t inferred.π1 A) :
  {result & (check_inferred wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      expected inferred = Some result) * cumulSpec0 typing Σ Γ Conv t result.π1 A}.
Proof.
  pose proof (assigned := (cumul_typing wfΣ Γ Conv t inferred.π1 A subjects).2).
  assert (assigned' : typing Σ Γ inferred.π1 A').
  { eapply type_Cumul; [exact assigned| |exact types].
    exact (cumul_typing wfΣ Γ Conv A A' (tSort s) types).2. }
  destruct (check_inferred_complete wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
    expected inferred assigned') as [result [success same]].
  exists result. split; [exact success|]. now rw same.
Qed.
End SearchAgreement.

Section SingleApplication.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hApp : Property2App Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (infer : forall Γ, wf_local Σ Γ -> forall raw, option (inferred_term (Σ := Σ) Γ raw)).

(** One application step succeeds for convertible reconstructions of the
    function and argument. The function's product caches need not be equal. *)
Theorem apply_single_argument_complete
    {Γ rawf rawa f a na sA sB A B} (hwΓ : wf_local Σ Γ)
    (head : inferred_term (Σ := Σ) Γ rawf)
    (argument : inferred_term (Σ := Σ) Γ rawa)
    (heads : cumulSpec0 typing Σ Γ Conv f head.π1 (tProd na sA sB A B))
    (arguments : cumulSpec0 typing Σ Γ Conv a argument.π1 A)
    (argument_success : infer Γ hwΓ rawa = Some argument) :
  {result & (apply_arguments wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      infer Γ hwΓ rawf head [rawa] = Some result) *
    cumulSpec0 typing Σ Γ Conv (tApp na sA sB A B f a) result.π1 (subst0 [a] B)}.
Proof.
  destruct (expose_product_complete wfΣ hInj normalize head_fuel head
    (cumul_typing wfΣ Γ Conv f head.π1 (tProd na sA sB A B) heads).2)
    as [product exposed].
  pose proof (same := expose_product_retains_subject wfΣ hInj normalize head_fuel head product exposed).
  destruct product as [f' [na' [sA' [sB' [A' [B' [[[hf' hA'] hB'] readf']]]]]]].
  cbn in same.
  assert (heads' : cumulSpec0 typing Σ Γ Conv f f' (tProd na sA sB A B)).
  { now rw same. }
  destruct (annotated_typing_boundary (wfΣ := wfΣ)
    (cumul_typing wfΣ Γ Conv f f' (tProd na sA sB A B) heads').1)
    as [s old_product].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hf') as [s' new_product].
  destruct (reconstructed_type_conversion wfΣ heads' hf') as [r products].
  destruct (property1_product_injective hInj Γ na na' sA sA' sB sB' A A' B B'
    s s' r old_product new_product products)
    as [names [domains [wf_domains [codomains [wf_codomains [domain_types codomain_types]]]]]].
  destruct (check_reconstructed_cast wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
    (unlift_TypUniv hA') domain_types argument arguments)
    as [checked [checked_success checked_agreement]].
  cbn [apply_arguments]. rw exposed argument_success checked_success.
  destruct checked as [a' [ha' read_a']].
  eexists. split; [reflexivity|].
  exact (reconstructed_application_conversion wfΣ hInj heads' checked_agreement hf').
Qed.
End SingleApplication.

(** Optional data can be read without inspecting the proofs built from its
    lookup equality. This also preserves a semantic property of the result. *)
Lemma from_some_complete {X Y : Type} {property : Y -> Type} reading next (value : X)
    (found : reading = Some value)
    (complete : forall proof, {result : Y & (next value proof = Some result) * property result}) :
    {result : Y & (from_some reading next = Some result) * property result}.
Proof.
  destruct reading as [present|]; [|discriminate found].
  injection found as equal. subst present. exact (complete eq_refl).
Qed.

Section EmptyArguments.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hApp : Property2App Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (infer : forall Γ, wf_local Σ Γ -> forall raw, option (inferred_term (Σ := Σ) Γ raw)).

(** A telescope with no assumptions is saturated without any recursive term
    inference. Local definitions are substituted while walking the telescope. *)
Lemma walk_empty_arguments_complete fuel Γ (hwΓ : wf_local Σ Γ) Δ
    (hwΔ : wf_local Σ (Γ ,,, List.rev Δ))
    (typed : ctx_inst (typing Σ) Γ [] Δ) (enough : #|Δ| <= fuel) :
  {result & (walk_arguments wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      infer fuel Γ hwΓ Δ hwΔ [] = Some result) * (result.π1 = [])}.
Proof.
  induction fuel as [|fuel ih] in Δ, hwΔ, typed, enough |- *;
    destruct Δ as [|[na [b|] A sd] Δ].
  - eexists. split; reflexivity.
  - cbn in enough. lia.
  - cbn in enough. lia.
  - eexists. split; reflexivity.
  - depelim typed.
    destruct (ih (subst_telescope [b] 0 Δ) (telescope_definition_context wfΣ hwΔ)
      typed ltac:(rw PCUICCtxInst.subst_telescope_length; cbn in enough; lia))
      as [result [success empty]].
    cbn [walk_arguments]. rw success. destruct result as [args [hargs readargs]].
    eexists. split; [reflexivity|exact empty].
  - depelim typed.
Qed.

Lemma saturated_empty_inductive_complete {Γ ind u md id} (hwΓ : wf_local Σ Γ)
    (declared : declared_inductive Σ ind md id)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (typed : ctx_inst (typing Σ) Γ [] (List.rev (ind_telescope md id u))) :
  {result & (infer_saturated_application wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      infer Γ hwΓ (Ast.tInd ind u) [] = Some result) * (result.π1 = tInd ind u [])}.
Proof.
  pose proof (lookup := declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared).
  apply declared_inductive_lookup_gen in lookup.
  change (lookup_inductive Σ ind = Some (md, id)) in lookup.
  cbn [infer_saturated_application].
  eapply from_some_complete; [exact lookup|]. intro certificate.
  destruct (instance_dec (Σ := Σ) md.(ind_universes) u) as [accepted|rejected] eqn:decision;
    [|exfalso; exact (rejected instance)].
  cbn [fst snd].
  rw decision.
  match goal with
  | |- context [walk_arguments _ _ _ _ _ _ _ _ _ _ _ _ ?hwΔ []] =>
    destruct (walk_empty_arguments_complete #|ind_telescope md id u| Γ hwΓ
      (List.rev (ind_telescope md id u)) hwΔ typed ltac:(rw List.length_rev; reflexivity))
      as [arguments [success empty]]
  end.
  rw success. destruct arguments as [args [hargs readargs]].
  eexists. split; [reflexivity|]. cbn in empty.
  change (tInd ind u args = tInd ind u []). now rw empty.
Qed.

Lemma saturated_empty_constructor_complete {Γ ind k u md id cd} (hwΓ : wf_local Σ Γ)
    (declared : declared_constructor Σ (ind, k) md id cd)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (typed : ctx_inst (typing Σ) Γ [] (List.rev (cstr_telescope ind md cd u))) :
  {result & (infer_saturated_application wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      infer Γ hwΓ (Ast.tConstruct ind k u) [] = Some result) * (result.π1 = tConstruct ind k u [])}.
Proof.
  pose proof (lookup := declared_constructor_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared).
  apply declared_constructor_lookup_gen in lookup.
  change (lookup_constructor Σ ind k = Some (md, id, cd)) in lookup.
  cbn [infer_saturated_application].
  eapply from_some_complete; [exact lookup|]. intro certificate.
  destruct (instance_dec (Σ := Σ) md.(ind_universes) u) as [accepted|rejected] eqn:decision;
    [|exfalso; exact (rejected instance)].
  cbn [fst snd].
  rw decision.
  match goal with
  | |- context [walk_arguments _ _ _ _ _ _ _ _ _ _ _ _ ?hwΔ []] =>
    destruct (walk_empty_arguments_complete #|cstr_telescope ind md cd u| Γ hwΓ
      (List.rev (cstr_telescope ind md cd u)) hwΔ typed ltac:(rw List.length_rev; reflexivity))
      as [arguments [success empty]]
  end.
  rw success. destruct arguments as [args [hargs readargs]].
  eexists. split; [reflexivity|]. cbn in empty.
  change (tConstruct ind k u args = tConstruct ind k u []). now rw empty.
Qed.
End EmptyArguments.

Lemma empty_arguments_context {cf : checker_flags} {Σ : global_env_ext} {Γ Γ' Δ}
    (typed : ctx_inst (typing Σ) Γ [] Δ) : ctx_inst (typing Σ) Γ' [] Δ.
Proof. revert Γ'. depind typed; intros Γ'; constructor; eauto. Qed.

Section ExecutableCompleteness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hApp : Property2App Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).
Local Abbreviation search :=
  (infer_template wfΣ hInj hNorm hApp normalize conversion_budget head_fuel guards).

Definition inference_agreement Γ raw t A fuel (hwΓ : wf_local Σ Γ) : Type :=
  {result & (search fuel Γ hwΓ raw = Some result) *
    cumulSpec0 typing Σ Γ Conv t result.π1 A}.

(** Context conversion is part of the induction statement: binder annotations
    recovered from a domain can differ from the reference annotations. *)
Definition eventual_reconstruction Γ raw t A : Type :=
  forall Γ', conv_ctx Σ Γ' Γ ->
    eventually (fun fuel => forall hwΓ', inference_agreement Γ' raw t A fuel hwΓ').

Lemma search_rel_complete fuel {Γ n A} (hwΓ : wf_local Σ Γ)
    (typed : typing Σ Γ (tRel n) A) :
    inference_agreement Γ (Ast.tRel n) (tRel n) A (S fuel) hwΓ.
Proof.
  destruct (principal_type_complete wfΣ typed) as [T [found principal]].
  cbn [principal_type] in found.
  destruct (nth_error Γ n) as [decl|] eqn:lookup; [|discriminate found].
  unfold inference_agreement. cbn [infer_template].
  eapply from_some_complete; [exact lookup|]. intro certificate.
  eexists. split; [reflexivity|]. now apply cumul_Refl.
Qed.

Lemma search_sort_complete fuel {Γ s} (hwΓ : wf_local Σ Γ) (valid : wf_sort Σ s) :
    inference_agreement Γ (Ast.tSort s) (tSort s) (tSort (Sort.super s)) (S fuel) hwΓ.
Proof.
  unfold inference_agreement. cbn [infer_template].
  destruct (decide_reflected (wf_sort_reflect Σ (s := s))) as [accepted|rejected].
  - eexists. split; [reflexivity|]. apply cumul_Refl. now apply type_Sort.
  - exfalso. exact (rejected valid).
Qed.

Lemma search_const_complete fuel {Γ c u decl} (hwΓ : wf_local Σ Γ)
    (declared : declared_constant Σ c decl)
    (instance : consistent_instance_ext Σ decl.(cst_universes) u) :
  inference_agreement Γ (Ast.tConst c u) (tConst c u) decl.(cst_type)@[u] (S fuel) hwΓ.
Proof.
  pose proof (lookup := declared_constant_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared).
  apply declared_constant_lookup_gen in lookup.
  change (lookup_constant Σ c = Some decl) in lookup.
  unfold inference_agreement. cbn [infer_template].
  eapply from_some_complete; [exact lookup|]. intro certificate.
  destruct (instance_dec (Σ := Σ) decl.(cst_universes) u) as [accepted|rejected].
  - eexists. split; [reflexivity|]. apply cumul_Refl. now eapply type_Const.
  - exfalso. exact (rejected instance).
Qed.

Lemma search_empty_inductive_complete fuel {Γ ind u md id} (hwΓ : wf_local Σ Γ)
    (declared : declared_inductive Σ ind md id)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (typed : ctx_inst (typing Σ) Γ [] (List.rev (ind_telescope md id u))) :
  inference_agreement Γ (Ast.tInd ind u) (tInd ind u []) (tSort id.(ind_sort)@[u]) (S fuel) hwΓ.
Proof.
  destruct (saturated_empty_inductive_complete wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
    (search fuel) hwΓ declared instance typed) as [result [found same]].
  unfold inference_agreement. cbn [infer_template]. rw found.
  exists result. split; [reflexivity|]. rw same.
  apply cumul_Refl. now eapply type_Ind.
Qed.

Lemma search_empty_constructor_complete fuel {Γ ind k u md id cd} (hwΓ : wf_local Σ Γ)
    (declared : declared_constructor Σ (ind, k) md id cd)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (typed : ctx_inst (typing Σ) Γ [] (List.rev (cstr_telescope ind md cd u))) :
  inference_agreement Γ (Ast.tConstruct ind k u) (tConstruct ind k u [])
    (cstr_node_type ind md cd u []) (S fuel) hwΓ.
Proof.
  destruct (saturated_empty_constructor_complete wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
    (search fuel) hwΓ declared instance typed) as [result [found same]].
  unfold inference_agreement. cbn [infer_template]. rw found.
  exists result. split; [reflexivity|]. rw same.
  apply cumul_Refl. now eapply type_Construct.
Qed.

Lemma reconstruction_Rel {Γ n decl} (hwΓ : wf_local Σ Γ)
    (lookup : nth_error Γ n = Some decl) :
  eventual_reconstruction Γ (Ast.tRel n) (tRel n) (lift0 (S n) decl.(decl_type)).
Proof.
  intros Γ' contexts. exists 1. intros fuel enough hwΓ'.
  destruct fuel; [lia|]. apply search_rel_complete.
  eapply context_conversion_typing; [exact contexts|exact hwΓ'|].
  now eapply type_Rel.
Qed.

Lemma reconstruction_Sort Γ s (valid : wf_sort Σ s) :
  eventual_reconstruction Γ (Ast.tSort s) (tSort s) (tSort (Sort.super s)).
Proof.
  intros Γ' contexts. exists 1. intros fuel enough hwΓ'.
  destruct fuel; [lia|]. now apply search_sort_complete.
Qed.

Lemma reconstruction_Const Γ c u decl
    (declared : declared_constant Σ c decl)
    (instance : consistent_instance_ext Σ decl.(cst_universes) u) :
  eventual_reconstruction Γ (Ast.tConst c u) (tConst c u) decl.(cst_type)@[u].
Proof.
  intros Γ' contexts. exists 1. intros fuel enough hwΓ'.
  destruct fuel; [lia|]. now apply search_const_complete.
Qed.

Lemma reconstruction_empty_Ind {Γ ind u md id}
    (declared : declared_inductive Σ ind md id)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (typed : ctx_inst (typing Σ) Γ [] (List.rev (ind_telescope md id u))) :
  eventual_reconstruction Γ (Ast.tInd ind u) (tInd ind u []) (tSort id.(ind_sort)@[u]).
Proof.
  intros Γ' contexts. exists 1. intros fuel enough hwΓ'.
  destruct fuel; [lia|]. eapply search_empty_inductive_complete; try eassumption.
  exact (empty_arguments_context (Γ' := Γ') typed).
Qed.

Lemma reconstruction_empty_Construct {Γ ind k u md id cd}
    (declared : declared_constructor Σ (ind, k) md id cd)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (typed : ctx_inst (typing Σ) Γ [] (List.rev (cstr_telescope ind md cd u))) :
  eventual_reconstruction Γ (Ast.tConstruct ind k u) (tConstruct ind k u [])
    (cstr_node_type ind md cd u []).
Proof.
  intros Γ' contexts. exists 1. intros fuel enough hwΓ'.
  destruct fuel; [lia|]. eapply search_empty_constructor_complete; try eassumption.
  exact (empty_arguments_context (Γ' := Γ') typed).
Qed.

(** Sorting, product exposure, and checking change an assignment without
    changing the reference subject. Their induction hypotheses can be reused
    after transporting the new assignment to the reconstructed context. *)
Lemma reconstruction_retype {Γ raw t A B}
    (complete : eventual_reconstruction Γ raw t A) (typed : typing Σ Γ t B) :
  eventual_reconstruction Γ raw t B.
Proof.
  intros Γ' contexts. destruct (complete Γ' contexts) as [bound success].
  exists bound. intros fuel enough hwΓ'.
  destruct (success fuel enough hwΓ') as [result [found subjects]].
  exists result. split; [exact found|].
  eapply (reconstructed_subject_retype wfΣ); [exact subjects|].
  exact (context_conversion_typing (wfΣ := wfΣ) contexts hwΓ' typed).
Qed.

(** Cast removal is complete once its two inference premises are complete.
    Both recovered terms may differ from the reference terms. *)
Lemma reconstruction_Cast {Γ rawt rawA kind t A s}
    (type_complete : eventual_reconstruction Γ rawA A (tSort s))
    (term_complete : eventual_reconstruction Γ rawt t A) :
  eventual_reconstruction Γ (Ast.tCast rawt kind rawA) t A.
Proof.
  intros Γ' contexts.
  destruct (type_complete Γ' contexts) as [type_bound types].
  destruct (term_complete Γ' contexts) as [term_bound terms].
  exists (S (Nat.max type_bound term_bound)). intros fuel enough hwΓ'.
  destruct fuel as [|fuel]; [lia|].
  destruct (types fuel ltac:(lia) hwΓ') as [inferredA [type_success type_agreement]].
  destruct (terms fuel ltac:(lia) hwΓ') as [inferredt [term_success term_agreement]].
  destruct (expose_reconstructed_sort wfΣ hInj hNorm normalize head_fuel
    inferredA type_agreement) as [sorted [sort_success [sorted_agreement sorts]]].
  destruct sorted as [A' [s' [hA' readA']]].
  destruct (check_reconstructed_cast wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
    hA' sorted_agreement inferredt term_agreement) as [checked [check_success checked_agreement]].
  unfold inference_agreement. cbn [infer_template].
  rw type_success sort_success term_success check_success.
  destruct checked as [t' [ht' readt']].
  eexists. split; [reflexivity|exact checked_agreement].
Qed.

(** This syntax fragment already includes non-reflexive type checks and nested
    cast removal. It imposes no typing or conversion rules of its own. *)
Fixpoint cast_fragment (raw : Ast.term) : bool :=
  match raw with
  | Ast.tRel _ | Ast.tSort _ | Ast.tConst _ _ => true
  | Ast.tCast t _ A => cast_fragment t && cast_fragment A
  | _ => false
  end.

Definition cast_fragment_reconstruction (j : elaboration_judgment) : Type :=
  match j with
  | ej_infer Γ raw t A | ej_check Γ raw t A =>
      cast_fragment raw = true -> wf_local Σ Γ -> eventual_reconstruction Γ raw t A
  | ej_sort Γ raw t s =>
      cast_fragment raw = true -> wf_local Σ Γ -> eventual_reconstruction Γ raw t (tSort s)
  | _ => unit
  end.

(** Completeness is proved by induction on the existing annotation derivation;
    the checking and sorting cases reuse its PCUIC recovery theorem. *)
Theorem annotation_cast_fragment_complete {j}
    (derivation : annotation_derivation wfΣ hInj hNorm hApp normalize conversion_budget j) :
  cast_fragment_reconstruction j.
Proof.
  induction derivation; cbn [cast_fragment_reconstruction cast_fragment] in *;
    try exact tt; try (intros fragment hw; discriminate fragment).
  - intros fragment hw. now apply reconstruction_Rel.
  - intros fragment hw. now apply reconstruction_Sort.
  - intros fragment hw. destruct rawf; discriminate fragment.
  - intros fragment hw. apply andb_true_iff in fragment as [term_fragment type_fragment].
    eapply reconstruction_Cast; [now apply IHderivation1|now apply IHderivation2].
  - intros fragment hw. now apply reconstruction_Const.
  - intros fragment hw. destruct rawargs; discriminate fragment.
  - intros fragment hw. destruct rawargs; discriminate fragment.
  - intros fragment hw. eapply reconstruction_retype; [now apply IHderivation|].
    eapply (transport_reduced_type wfΣ hInj); [|exact w].
    exact (annotation_recovery wfΣ hInj hNorm hApp normalize conversion_budget derivation hw).
  - intros fragment hw. eapply reconstruction_retype; [now apply IHderivation|].
    eapply type_Cumul;
      [exact (annotation_recovery wfΣ hInj hNorm hApp normalize conversion_budget derivation hw)
      |exact hexpected|].
    exact ((isconv_term_view_iff wfΣ hInj hNorm hApp conversion_budget normalize
      hinferred hexpected).1 e).
Qed.

(** The public checking function recovers a convertible PCUIC term from any
    checking derivation in the fragment, at every sufficiently large fuel. *)
Theorem check_cast_fragment_complete {Γ raw t A s}
    (derivation : annotation_derivation wfΣ hInj hNorm hApp normalize conversion_budget
      (ej_check Γ raw t A)) (supported : cast_fragment raw = true)
    (hwΓ : wf_local Σ Γ) (expected : typing Σ Γ A (tSort s)) :
  eventually (fun fuel =>
    {result & (check_template wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
        guards fuel hwΓ raw expected = Some result) *
      cumulSpec0 typing Σ Γ Conv t result.π1 A}).
Proof.
  destruct (annotation_cast_fragment_complete derivation supported hwΓ
    Γ (cumul_ctx_pb_refl hwΓ)) as [bound complete].
  exists bound. intros fuel enough.
  destruct (complete fuel enough hwΓ) as [inferred [found agreement]].
  destruct (check_reconstructed_term wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
    expected inferred agreement) as [result [checked subjects]].
  exists result. split; [|exact subjects].
  unfold check_template. now rw found.
Qed.
End ExecutableCompleteness.
