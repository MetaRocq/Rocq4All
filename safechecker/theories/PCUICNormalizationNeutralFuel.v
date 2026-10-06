(* Distributed under the terms of the MIT license. *)
(** * Computational certificates for neutral evaluation *)
From MetaRocq.Utils Require Import utils.
From Equations.Prop Require Import DepElim.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICLiftSubst PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalFormEquality.
From MetaRocq.PCUIC.Conversion Require PCUICDeepNormalDeterminism.
From MetaRocq.SafeChecker Require Import PCUICNormalization PCUICNormalizationProperties
  PCUICNormalizationCompleteness PCUICNormalizationFuel PCUICNormalizationHeadFuel
  PCUICNormalizationTypeFuel PCUICNormalizationTermFuel PCUICNormalizationHeadProperties
  PCUICSafeConversionView TemplateAnnotationSearch.
From Stdlib Require Import ssreflect ssrbool Eqdep_dec.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section NeutralFuel.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

(** A runtime cache exposes its inferred type at weak-head form. When a
    reference certificate already has a weak-head inferred type, the two
    types coincide by computational determinism. *)
Lemma computed_neutral_type_endpoint Γ t n A s
    (reference : deep_neutral Σ Γ t n A s)
    (normal : whnf Σ Γ A) (head : computed_neutral (Σ := Σ) Γ t) :
  head.(neutral_type) = A.
Proof.
  destruct (PCUICDeepNormalDeterminism.normal_derivation_determinism wfΣ _ reference
    head.(neutral_form) head.(neutral_type) head.(neutral_sort) head.(neutral_derivation)).2
    as [join [left right]].
  assert (leftEndpoint : join = A).
  { exact (whred_from_whnf wfΣ Γ A join normal left). }
  assert (rightEndpoint : join = head.(neutral_type)).
  { exact (whred_from_whnf wfΣ Γ _ join
      (computed_type_head_whnf _ head.(neutral_type_derivation)) right). }
  congruence.
Qed.

(** The application certificate records every comparison the worker checks.
    Determinism transfers these comparisons to its computed caches. *)
Lemma computational_application_cache_constraints Γ na sa sb A B f nf Tf S nTf nA nB
    (function : deep_neutral Σ Γ f nf Tf S)
    (functionType : deep_type Σ Γ Tf nTf S)
    (domain : deep_type Σ Γ A nA sa)
    (codomain : deep_type Σ (Γ ,, vass na sa A) B nB sb)
    mA (computedDomain : deep_type Σ Γ A mA sa)
    mB (computedCodomain : deep_type Σ (Γ ,, vass na sa A) B mB sb)
    (head : computed_neutral (Σ := Σ) Γ f) :
  (match Tf with tProd _ _ _ _ _ => True | _ => False end) ->
  normal_sort_eqb Σ S (Sort.sort_of_product sa sb) = true ->
  normal_form_eqb Σ nTf (nfProd na.(binder_relevance) sa sb nA nB) = true ->
  ({na' : aname & {sa' : sort & {sb' : sort & {A' : term & {B' : term &
    head.(neutral_type) = tProd na' sa' sb' A' B'}}}}}) *
  ((normal_sort_eqb Σ head.(neutral_sort) (Sort.sort_of_product sa sb) = true) *
   (normal_form_eqb Σ head.(neutral_type_form)
      (nfProd na.(binder_relevance) sa sb mA mB) = true)).
Proof.
  intros product sorts forms.
  assert (normal : whnf Σ Γ Tf).
  { destruct Tf; try contradiction. apply dn_whnf_prod. }
  pose proof (computed_neutral_type_endpoint Γ f nf Tf S function normal head) as endpoint.
  destruct head as [mf T U mT neutral typeNormal]. cbn in endpoint |- *.
  subst T.
  destruct (PCUICDeepNormalDeterminism.deep_type_unique wfΣ functionType
    (lift_computed_type Γ Tf mT U typeNormal)) as [incomingEq incomingSort].
  destruct (PCUICDeepNormalDeterminism.deep_type_unique wfΣ domain computedDomain)
    as [domainEq domainSort].
  destruct (PCUICDeepNormalDeterminism.deep_type_unique wfΣ codomain computedCodomain)
    as [codomainEq codomainSort].
  split.
  - destruct Tf; try contradiction. do 5 eexists. reflexivity.
  - split.
    + eapply normal_sort_eqb_trans; [apply normal_sort_eqb_sym; exact incomingSort|exact sorts].
    + eapply normal_form_eqb_trans; [apply normal_form_eqb_sym; exact incomingEq|].
      eapply normal_form_eqb_trans; [exact forms|].
      cbn [normal_form_eqb].
      rw eqb_refl !normal_sort_eqb_refl domainEq codomainEq. reflexivity.
Qed.

Lemma normalize_application_neutral_computational_success
    (worker : normalization_worker (Σ := Σ)) Γ na sa sb A B f a
    (original : whne Σ Γ (tApp na sa sb A B f a))
    nf Tf S nTf nA nB
    (function : deep_neutral Σ Γ f nf Tf S)
    (functionType : deep_type Σ Γ Tf nTf S)
    (domain : deep_type Σ Γ A nA sa)
    (codomain : deep_type Σ (Γ ,, vass na sa A) B nB sb)
    (head : computed_neutral (Σ := Σ) Γ f)
    mA (hA : deep_type Σ Γ A mA sa)
    mB (hB : deep_type Σ (Γ ,, vass na sa A) B mB sb)
    narg (harg : deep_normal Σ Γ a narg A mA sa)
    nresult (hresult : deep_type Σ Γ (subst0 [a] B) nresult sb) :
  isFixApp f = false -> isSortRel sa na.(binder_relevance) ->
  (match Tf with tProd _ _ _ _ _ => True | _ => False end) ->
  normal_sort_eqb Σ S (Sort.sort_of_product sa sb) = true ->
  normal_form_eqb Σ nTf (nfProd na.(binder_relevance) sa sb nA nB) = true ->
  original_neutral worker Γ (tApp na sa sb A B f a) = Some original ->
  worker (task_neutral Γ f (Sort.sort_of_product sa sb)) = Some head ->
  worker (task_type Γ A sa) = Some (existT _ mA hA) ->
  worker (task_type (Γ ,, vass na sa A) B sb) = Some (existT _ mB hB) ->
  worker (task_term Γ a A mA sa hA) = Some (existT _ narg harg) ->
  worker (task_type Γ (subst0 [a] B) sb) = Some (existT _ nresult hresult) ->
  normalize_application_neutral worker Γ na sa sb A B f a <> None.
Proof.
  intros notfix relevance product sorts forms source headSuccess domainSuccess
    codomainSuccess argumentSuccess resultSuccess.
  destruct (computational_application_cache_constraints Γ na sa sb A B f nf Tf S nTf nA nB
    function functionType domain codomain mA hA mB hB head product sorts forms)
    as [shape [computedSorts computedForms]].
  destruct head as [mf T U mT neutral typeNormal]. cbn in shape, computedSorts, computedForms.
  eapply normalize_application_neutral_success;
    [exact source|exact notfix|exact relevance|exact headSuccess|exact shape|
     exact computedSorts|exact domainSuccess|exact codomainSuccess|exact computedForms|
     exact argumentSuccess|exact resultSuccess].
Qed.
(** Inferred types may still contain reductions in the reference certificate.
    Their weak-head representatives coincide with the runtime cache, so their
    normal forms and sorts compare without a declarative typing argument. *)
Lemma computational_neutral_cache_agreement Γ t n A s nA
    (reference : deep_neutral Σ Γ t n A s)
    (typeReference : deep_type Σ Γ A nA s)
    (head : computed_neutral (Σ := Σ) Γ t) :
  (normal_form_eqb Σ nA head.(neutral_type_form) = true) *
  (normal_sort_eqb Σ s head.(neutral_sort) = true).
Proof.
  destruct (type_head Γ A nA s typeReference) as [A' [red normal]].
  destruct (PCUICDeepNormalDeterminism.normal_derivation_determinism wfΣ _ reference
    head.(neutral_form) head.(neutral_type) head.(neutral_sort) head.(neutral_derivation)).2
    as [join [left right]].
  assert (joinEndpoint : join = head.(neutral_type)).
  { exact (whred_from_whnf wfΣ Γ _ join
      (computed_type_head_whnf _ head.(neutral_type_derivation)) right). }
  subst join.
  pose (runtimeRed := dn_red_type Σ Γ A head.(neutral_type) s left
    (computed_type_head_whnf _ head.(neutral_type_derivation))).
  pose proof (PCUICDeepNormalDeterminism.normal_derivation_determinism wfΣ _ red
    head.(neutral_type) s runtimeRed) as endpoint.
  rw endpoint in normal.
  exact (PCUICDeepNormalDeterminism.deep_type_unique wfΣ
    (lift_computed_type Γ _ nA s normal)
    (lift_computed_type Γ _ _ _ head.(neutral_type_derivation))).
Qed.

Lemma normalize_term_neutral_computational_success
    (worker : normalization_worker (Σ := Σ)) Γ t A nA s
    (hA : deep_type_whnf Σ Γ A nA s)
    n T S nT (reference : deep_neutral Σ Γ t n T S)
    (typeReference : deep_type Σ Γ T nT S)
    (head : computed_neutral (Σ := Σ) Γ t) :
  normal_sort_eqb Σ s S = true -> normal_form_eqb Σ nA nT = true ->
  (match A with tProd _ _ _ _ _ => False | _ => True end) ->
  (forall i u args md id, A = tInd i u args ->
    declared_inductive Σ i md id -> eta_record id = false) ->
  worker (task_neutral Γ t s) = Some head ->
  normalize_term_neutral wfΣ worker Γ t A nA s hA <> None.
Proof.
  intros sorts forms nonproduct nonrecord success.
  pose proof (non_eta_type_complete wfΣ Γ A nA s hA nonproduct nonrecord) as noneta.
  destruct (computational_neutral_cache_agreement Γ t n T S nT reference typeReference head)
    as [cacheForms cacheSorts].
  assert (computedSorts : normal_sort_eqb Σ s head.(neutral_sort) = true).
  { eapply normal_sort_eqb_trans; [exact sorts|exact cacheSorts]. }
  assert (computedForms : normal_form_eqb Σ nA head.(neutral_type_form) = true).
  { eapply normal_form_eqb_trans; [exact forms|exact cacheForms]. }
  destruct head as [nf Tf sr nTf hf hTf]. cbn in computedSorts, computedForms.
  unfold normalize_term_neutral.
  destruct (non_eta_type wfΣ A) as [[nonprod nonrec]|]; [|contradiction].
  rw success.
  apply verified_not_none; [exact computedSorts|intro sortWitness].
  apply verified_not_none; [exact computedForms|intro typeWitness]. discriminate.
Qed.

(** Projection and case annotations can request the stored inductive at a
    different representative of its sort. Type determinism transfers both
    its sort and its form to that computed request. *)
Lemma computational_inductive_cache_constraints Γ c I nI sr nc Tc src nTc
    (storedType : deep_type Σ Γ I nI sr)
    (reference : deep_neutral Σ Γ c nc Tc src)
    (referenceType : deep_type Σ Γ Tc nTc src)
    mI requested (computedType : deep_type Σ Γ I mI requested)
    (head : computed_neutral (Σ := Σ) Γ c) :
  (match Tc with tInd _ _ _ => True | _ => False end) ->
  normal_sort_eqb Σ src sr = true -> normal_form_eqb Σ nI nTc = true ->
  ({i : inductive & {u : Instance.t & {args : list term &
    head.(neutral_type) = tInd i u args}}}) *
  ((normal_sort_eqb Σ head.(neutral_sort) requested = true) *
   (normal_form_eqb Σ mI head.(neutral_type_form) = true)).
Proof.
  intros inductive sorts forms.
  assert (normal : whnf Σ Γ Tc).
  { destruct Tc; try contradiction. apply dn_whnf_ind. }
  pose proof (computed_neutral_type_endpoint Γ c nc Tc src reference normal head) as endpoint.
  destruct (computational_neutral_cache_agreement Γ c nc Tc src nTc
    reference referenceType head) as [cacheForms cacheSorts].
  destruct (PCUICDeepNormalDeterminism.deep_type_unique wfΣ storedType computedType)
    as [storedForms storedSorts].
  split.
  - destruct Tc; try contradiction. do 3 eexists. exact endpoint.
  - split.
    + eapply normal_sort_eqb_trans; [apply normal_sort_eqb_sym; exact cacheSorts|].
      eapply normal_sort_eqb_trans; [exact sorts|exact storedSorts].
    + eapply normal_form_eqb_trans; [apply normal_form_eqb_sym; exact storedForms|].
      eapply normal_form_eqb_trans; [exact forms|exact cacheForms].
Qed.

Lemma normalize_projection_neutral_success (worker : normalization_worker (Σ := Σ))
    Γ p u params s c md id cd pd
    (original : whne Σ Γ (tProj p u params s c))
    nI (hI : deep_type Σ Γ (tInd p.(proj_ind) u params) nI id.(ind_sort)@[u])
    nparams (hparams : deep_args Σ Γ params
      (List.rev (subst_instance u (md.(ind_params) : context))) nparams)
    (head : computed_neutral (Σ := Σ) Γ c)
    nfield (hfield : deep_type Σ Γ
      (subst0 (c :: List.rev params) pd.(proj_type)@[u]) nfield s) :
  declared_projection Σ p md id cd pd ->
  consistent_instance_ext Σ md.(ind_universes) u -> #|params| = md.(ind_npars) ->
  ({i : inductive & {u' : Instance.t & {args : list term &
    head.(neutral_type) = tInd i u' args}}}) ->
  normal_sort_eqb Σ head.(neutral_sort) id.(ind_sort)@[u] = true ->
  normal_form_eqb Σ nI head.(neutral_type_form) = true ->
  compare_sort Σ Conv pd.(proj_sort)@[u] s ->
  original_neutral worker Γ (tProj p u params s c) = Some original ->
  worker (task_type Γ (tInd p.(proj_ind) u params) id.(ind_sort)@[u]) = Some (existT _ nI hI) ->
  worker (task_args Γ params (List.rev (subst_instance u md.(ind_params)))) = Some (existT _ nparams hparams) ->
  worker (task_neutral Γ c id.(ind_sort)@[u]) = Some head ->
  worker (task_type Γ (subst0 (c :: List.rev params) pd.(proj_type)@[u]) s) = Some (existT _ nfield hfield) ->
  normalize_projection_neutral worker Γ p u params s c <> None.
Proof.
  intros declared instance length [i [u' [args shape]]] sorts forms fieldSort source
    stored parameters scrutinee field.
  assert (lookup : lookup_projection Σ p = Some (md, id, cd, pd)).
  { apply declared_projection_lookup_gen.
    exact (declared_projection_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared). }
  assert (npars : md.(ind_npars) = p.(proj_npars)) by exact (proj2 (proj2 declared)).
  unfold normalize_projection_neutral.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (lookup_projection Σ p) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_not_none with (next := fn0) (observed := Some (md, id, cd, pd));
      [exact lookup|intro evidence]
    end
  end.
  cbn beta iota zeta.
  destruct (Nat.eq_dec md.(ind_npars) p.(proj_npars)); [|contradiction].
  destruct (instance_dec (Σ := Σ) md.(ind_universes) u); [|contradiction].
  destruct (Nat.eq_dec #|params| md.(ind_npars)); [|contradiction].
  rw source stored parameters scrutinee.
  destruct head as [nf T sr nT neutral typeNormal]. cbn in shape, sorts, forms.
  subst T. cbn beta iota zeta.
  apply verified_not_none; [exact sorts|intro sortWitness].
  apply verified_not_none; [exact forms|intro typeWitness].
  rw field.
  apply verified_not_none; [now apply normal_sort_eqb_spec|intro fieldWitness]. discriminate.
Qed.

Lemma normalize_case_components_success (worker : normalization_worker (Σ := Σ))
    Γ ci md id p brs :
  worker (task_args Γ (p.(pparams) ++ p.(pindices))
    (List.rev (ind_telescope md id p.(puinst)))) <> None ->
  worker (task_context Γ (case_predicate_context ci.(ci_ind) md id p)) <> None ->
  worker (task_type (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
    p.(preturn) p.(psort)) <> None ->
  worker (task_branches Γ ci md id p 0 id.(ind_ctors) brs) <> None ->
  normalize_case_components worker Γ ci md id p brs <> None.
Proof.
  intros arguments context returnType branches.
  unfold normalize_case_components.
  destruct (worker (task_args Γ (p.(pparams) ++ p.(pindices))
    (List.rev (ind_telescope md id p.(puinst))))) as [[nargs hargs]|]; [|contradiction].
  destruct (worker (task_context Γ (case_predicate_context ci.(ci_ind) md id p)))
    as [[nctx hctx]|]; [|contradiction].
  destruct (worker (task_type (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
    p.(preturn) p.(psort))) as [[nret hret]|]; [|contradiction].
  destruct (worker (task_branches Γ ci md id p 0 id.(ind_ctors) brs))
    as [[nbs hbs]|]; [discriminate|contradiction].
Qed.

Lemma normalize_case_neutral_relevant_success (worker : normalization_worker (Σ := Σ))
    Γ ci p c brs md id nI sr nc Tc src nTc
    (original : whne Σ Γ (tCase ci p c brs))
    (storedType : deep_type Σ Γ
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) nI sr)
    (reference : deep_neutral Σ Γ c nc Tc src)
    (referenceType : deep_type Σ Γ Tc nTc src) :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  normal_case_constraints Σ ci p p.(psort) md id ->
  (match Tc with tInd _ _ _ => True | _ => False end) ->
  normal_sort_eqb Σ src sr = true -> normal_form_eqb Σ nI nTc = true ->
  original_neutral worker Γ (tCase ci p c brs) = Some original ->
  normalize_case_components worker Γ ci md id p brs <> None ->
  normalize_type_head worker Γ
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) id.(ind_sort)@[p.(puinst)] <> None ->
  worker (task_neutral Γ c id.(ind_sort)@[p.(puinst)]) <> None ->
  worker (task_type Γ (case_result_type ci md id p p.(pindices) c) p.(psort)) <> None ->
  normalize_case_neutral worker Γ ci p c brs <> None.
Proof.
  intros declared relevance constraints inductive sorts forms source components stored scrutinee result.
  assert (lookup : lookup_inductive Σ ci.(ci_ind) = Some (md, id)).
  { apply declared_inductive_lookup_gen.
    exact (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared). }
  destruct (checked_case_constraints_complete ci p md id constraints) as [checked checkSuccess].
  unfold normalize_case_neutral.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (lookup_inductive Σ ci.(ci_ind)) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_not_none with (next := fn0) (observed := Some (md, id));
      [exact lookup|intro evidence]
    end
  end.
  cbn beta iota zeta. rw checkSuccess.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (ind_relevance id) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_not_none with (next := fn0) (observed := Relevant);
      [exact relevance|intro evidenceRel]
    end
  end.
  cbn beta iota zeta. rw source.
  destruct (normalize_case_components worker Γ ci md id p brs) as [data|]; [|contradiction].
  destruct (normalize_type_head worker Γ
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) id.(ind_sort)@[p.(puinst)])
    as [[mI hI]|]; [|contradiction].
  destruct (worker (task_neutral Γ c id.(ind_sort)@[p.(puinst)])) as [head|]; [|contradiction].
  destruct (computational_inductive_cache_constraints Γ c
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) nI sr nc Tc src nTc
    storedType reference referenceType mI id.(ind_sort)@[p.(puinst)]
    (lift_computed_type Γ _ mI _ hI) head inductive sorts forms)
    as [[i [u [args shape]]] [cacheSorts cacheForms]].
  destruct head as [nf T S nT neutral typeNormal]. cbn in shape, cacheSorts, cacheForms.
  subst T. cbn beta iota zeta.
  apply verified_not_none; [exact cacheSorts|intro sortWitness].
  apply verified_not_none; [exact cacheForms|intro typeWitness].
  unfold finish_neutral.
  destruct (worker (task_type Γ (case_result_type ci md id p p.(pindices) c) p.(psort)))
    as [[nresult hresult]|]; [discriminate|contradiction].
Qed.

Context (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

Lemma normalize_term_head_neutral_computational_success
    (worker : normalization_worker (Σ := Σ)) Γ t A nA s
    (hA : deep_type_whnf Σ Γ A nA s) (normal : whnf Σ Γ t)
    n T S nT (reference : deep_neutral Σ Γ t n T S)
    (typeReference : deep_type Σ Γ T nT S)
    (result : computed_neutral (Σ := Σ) Γ t) :
  whne Σ Γ t -> normal_sort_eqb Σ s S = true -> normal_form_eqb Σ nA nT = true ->
  (match A with tProd _ _ _ _ _ => False | _ => True end) ->
  (forall i u args md id, A = tInd i u args ->
    declared_inductive Σ i md id -> eta_record id = false) ->
  worker (task_neutral Γ t s) = Some result ->
  normalize_term_head wfΣ guards worker Γ t A nA s hA normal <> None.
Proof.
  intros neutral sorts forms nonproduct nonrecord success.
  pose proof (PCUICDeepNormalDeterminism.whne_not_value_former Γ t neutral)
    as notvalue.
  depelim hA.
  - destruct t; try discriminate notvalue;
      cbn [normalize_term_head normalize_term_head_certificate normalize_term_sort];
      eapply normalize_term_neutral_computational_success; eauto.
  - contradiction.
  - cbn [normalize_term_head normalize_term_head_certificate normalize_term_ind].
    unfold normalize_term_ind.
    lazymatch goal with |- ?F ?witness <> None =>
      let abstracted := eval pattern (eta_record idecl) at 1 in F in
      lazymatch abstracted with ?fn ?input =>
        eapply observed_not_none with (next := fn) (observed := false);
        [exact (nonrecord i u args mdecl idecl eq_refl d)|intro eta]
      end
    end.
    cbn.
    destruct t; try discriminate notvalue.
    all: cbn beta iota zeta.
    all: try solve [unfold normalize_term_ind_other;
      cbn [decompose_app decompose_app_rec computational_decomposition
        computational_decomposition_rec];
      eapply normalize_term_neutral_computational_success; eauto].
    all: lazymatch type of neutral with whne _ _ ?term =>
      pose proof (computational_decomposition term) as decomposition;
      destruct (decompose_app term) as [head arguments] eqn:parts;
      cbn in decomposition;
      unfold normalize_term_ind_other;
      lazymatch goal with |- ?F ?witness <> None =>
        let abstracted := eval pattern (decompose_app term) at 1 in F in
        lazymatch abstracted with ?fn ?input =>
          eapply observed_not_none with (next := fn) (observed := (head, arguments));
          [exact parts|intro same]
        end
      end
    end.
    all: cbn beta iota zeta.
    all: apply (@transport_option_not_none term
      (fun t0 => {n : normal_form & deep_normal_whnf Σ Γ t0 n
        (tInd i u args) (nfInd i (normal_instance u) nargs) s}) _ _ same).
    all: destruct head.
    all: cbn [fst snd] in decomposition |- *.
    all: try solve [lazymatch type of decomposition with
      | ?term = mkApps (tCoFix ?ds ?idx) ?args =>
        assert (impossible : whne Σ Γ (mkApps (tCoFix ds idx) args))
          by (rw -decomposition; exact neutral);
        exact (False_rect _ (PCUICDeepNormalDeterminism.whne_not_mkApps_cofix
          Γ ds idx args impossible))
      end].
    all: rw -decomposition.
    all: eapply normalize_term_neutral_computational_success; eauto.
  - cbn [normalize_term_head normalize_term_head_certificate].
    eapply normalize_term_neutral_computational_success; eauto.
Qed.

(** The argument entry point supplies the exact domain certificate needed by
    its term query. Fuel monotonicity preserves this shared cache when all
    recursive calls are brought to one fuel. *)
Lemma computational_neutral_application_fuel Γ na sa sb A B f a hint
    nf Tf S nTf nA nB
    (original : whne Σ Γ (tApp na sa sb A B f a))
    (function : deep_neutral Σ Γ f nf Tf S)
    (functionType : deep_type Σ Γ Tf nTf S)
    (domain : deep_type Σ Γ A nA sa)
    (codomain : deep_type Σ (Γ ,, vass na sa A) B nB sb) :
  isFixApp f = false -> isSortRel sa na.(binder_relevance) ->
  (match Tf with tProd _ _ _ _ _ => True | _ => False end) ->
  normal_sort_eqb Σ S (Sort.sort_of_product sa sb) = true ->
  normal_form_eqb Σ nTf (nfProd na.(binder_relevance) sa sb nA nB) = true ->
  query_fuel_bound wfΣ guards (task_head Γ (tApp na sa sb A B f a)) ->
  query_fuel_bound wfΣ guards (task_neutral Γ f (Sort.sort_of_product sa sb)) ->
  {fuel : nat & normalize_with_fuel wfΣ guards fuel Γ a A sa <> None} ->
  query_fuel_bound wfΣ guards (task_type (Γ ,, vass na sa A) B sb) ->
  query_fuel_bound wfΣ guards (task_type Γ (subst0 [a] B) sb) ->
  query_fuel_bound wfΣ guards (task_neutral Γ (tApp na sa sb A B f a) hint).
Proof.
  intros notfix relevance product sorts forms [sourceFuel [sourceHead sourceSuccess]]
    [functionFuel [head functionSuccess]] entry [codomainFuel [[mB hB] codomainSuccess]]
    [resultFuel [[nresult hresult] resultSuccess]].
  destruct (normalize_with_fuel_bound wfΣ guards Γ a A sa entry)
    as [entryFuel [mA [hA [narg [harg [domainSuccess argumentSuccess]]]]]].
  destruct (run_original_neutral_complete wfΣ guards sourceFuel Γ
    (tApp na sa sb A B f a) sourceHead original sourceSuccess) as [sourceNeutral sourceCache].
  pose (fuel := (sourceFuel + functionFuel + entryFuel + codomainFuel + resultFuel)%nat).
  assert (sourceLater : original_neutral (run_normalization wfΣ guards fuel)
    Γ (tApp na sa sb A B f a) = Some sourceNeutral).
  { eapply original_neutral_extends; [|exact sourceCache].
    apply run_normalization_extends. unfold fuel. lia. }
  pose proof (run_normalization_extends wfΣ guards functionFuel fuel ltac:(unfold fuel; lia)
    _ _ functionSuccess) as functionLater.
  pose proof (run_normalization_extends wfΣ guards entryFuel fuel ltac:(unfold fuel; lia)
    _ _ domainSuccess) as domainLater.
  pose proof (run_normalization_extends wfΣ guards entryFuel fuel ltac:(unfold fuel; lia)
    _ _ argumentSuccess) as argumentLater.
  pose proof (run_normalization_extends wfΣ guards codomainFuel fuel ltac:(unfold fuel; lia)
    _ _ codomainSuccess) as codomainLater.
  pose proof (run_normalization_extends wfΣ guards resultFuel fuel ltac:(unfold fuel; lia)
    _ _ resultSuccess) as resultLater.
  assert (notfixapp : isFixApp (tApp na sa sb A B f a) = false).
  { unfold isFixApp. rw (head_tapp (mk_app_annot na sa sb A B a) f). exact notfix. }
  apply (query_fuel_bound_of_success wfΣ guards _ (Datatypes.S fuel)).
  change (normalize_neutral guards (run_normalization wfΣ guards fuel)
    Γ (tApp na sa sb A B f a) hint <> None).
  unfold normalize_neutral. rw notfixapp.
  exact (normalize_application_neutral_computational_success
    (run_normalization wfΣ guards fuel) Γ na sa sb A B f a sourceNeutral
    nf Tf S nTf nA nB function functionType domain codomain head mA hA mB hB
    narg harg nresult hresult notfix relevance product sorts forms sourceLater
    functionLater domainLater codomainLater argumentLater resultLater).
Defined.
(** Projection fuel combines the recursive queries while checking the cached
    inductive type against the sort requested by the evaluator. *)
Lemma computational_neutral_projection_fuel Γ p u params s c md id cd pd hint
    nI sr nc Tc src nTc
    (original : whne Σ Γ (tProj p u params s c))
    (storedType : deep_type Σ Γ (tInd p.(proj_ind) u params) nI sr)
    (reference : deep_neutral Σ Γ c nc Tc src)
    (referenceType : deep_type Σ Γ Tc nTc src) :
  declared_projection Σ p md id cd pd ->
  consistent_instance_ext Σ md.(ind_universes) u -> #|params| = md.(ind_npars) ->
  (match Tc with tInd _ _ _ => True | _ => False end) ->
  normal_sort_eqb Σ src sr = true -> normal_form_eqb Σ nI nTc = true ->
  compare_sort Σ Conv pd.(proj_sort)@[u] s ->
  query_fuel_bound wfΣ guards (task_head Γ (tProj p u params s c)) ->
  query_fuel_bound wfΣ guards
    (task_type Γ (tInd p.(proj_ind) u params) id.(ind_sort)@[u]) ->
  query_fuel_bound wfΣ guards
    (task_args Γ params (List.rev (subst_instance u md.(ind_params)))) ->
  query_fuel_bound wfΣ guards (task_neutral Γ c id.(ind_sort)@[u]) ->
  query_fuel_bound wfΣ guards
    (task_type Γ (subst0 (c :: List.rev params) pd.(proj_type)@[u]) s) ->
  query_fuel_bound wfΣ guards (task_neutral Γ (tProj p u params s c) hint).
Proof.
  intros declared instance length inductive sorts forms fieldSort
    [sourceFuel [sourceHead sourceSuccess]] [storedFuel [[mI hI] storedSuccess]]
    [paramsFuel [[nparams hparams] paramsSuccess]]
    [scrutineeFuel [head scrutineeSuccess]] [fieldFuel [[nfield hfield] fieldSuccess]].
  destruct (computational_inductive_cache_constraints Γ c
    (tInd p.(proj_ind) u params) nI sr nc Tc src nTc storedType reference
    referenceType mI id.(ind_sort)@[u] hI head inductive sorts forms)
    as [shape [cacheSorts cacheForms]].
  destruct (run_original_neutral_complete wfΣ guards sourceFuel Γ
    (tProj p u params s c) sourceHead original sourceSuccess) as [sourceNeutral sourceCache].
  pose (fuel := (sourceFuel + storedFuel + paramsFuel + scrutineeFuel + fieldFuel)%nat).
  assert (sourceLater : original_neutral (run_normalization wfΣ guards fuel)
    Γ (tProj p u params s c) = Some sourceNeutral).
  { eapply original_neutral_extends; [|exact sourceCache].
    apply run_normalization_extends. unfold fuel. lia. }
  pose proof (run_normalization_extends wfΣ guards storedFuel fuel ltac:(unfold fuel; lia)
    _ _ storedSuccess) as storedLater.
  pose proof (run_normalization_extends wfΣ guards paramsFuel fuel ltac:(unfold fuel; lia)
    _ _ paramsSuccess) as paramsLater.
  pose proof (run_normalization_extends wfΣ guards scrutineeFuel fuel ltac:(unfold fuel; lia)
    _ _ scrutineeSuccess) as scrutineeLater.
  pose proof (run_normalization_extends wfΣ guards fieldFuel fuel ltac:(unfold fuel; lia)
    _ _ fieldSuccess) as fieldLater.
  apply (query_fuel_bound_of_success wfΣ guards _ (Datatypes.S fuel)).
  change (normalize_neutral guards (run_normalization wfΣ guards fuel)
    Γ (tProj p u params s c) hint <> None).
  cbn [normalize_neutral isFixApp PCUICAstUtils.head].
  exact (normalize_projection_neutral_success (run_normalization wfΣ guards fuel)
    Γ p u params s c md id cd pd sourceNeutral mI hI nparams hparams head
    nfield hfield declared instance length shape cacheSorts cacheForms fieldSort
    sourceLater storedLater paramsLater scrutineeLater fieldLater).
Defined.

Lemma computational_neutral_relevant_case_fuel Γ ci p c brs md id hint
    nI sr nc Tc src nTc
    (original : whne Σ Γ (tCase ci p c brs))
    (storedType : deep_type Σ Γ
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) nI sr)
    (reference : deep_neutral Σ Γ c nc Tc src)
    (referenceType : deep_type Σ Γ Tc nTc src) :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  normal_case_constraints Σ ci p p.(psort) md id ->
  (match Tc with tInd _ _ _ => True | _ => False end) ->
  normal_sort_eqb Σ src sr = true -> normal_form_eqb Σ nI nTc = true ->
  query_fuel_bound wfΣ guards (task_head Γ (tCase ci p c brs)) ->
  query_fuel_bound wfΣ guards (task_args Γ (p.(pparams) ++ p.(pindices))
    (List.rev (ind_telescope md id p.(puinst)))) ->
  query_fuel_bound wfΣ guards (task_context Γ (case_predicate_context ci.(ci_ind) md id p)) ->
  query_fuel_bound wfΣ guards (task_type (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
    p.(preturn) p.(psort)) ->
  query_fuel_bound wfΣ guards (task_branches Γ ci md id p 0 id.(ind_ctors) brs) ->
  type_head_fuel_bound wfΣ guards Γ
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) id.(ind_sort)@[p.(puinst)] ->
  query_fuel_bound wfΣ guards (task_neutral Γ c id.(ind_sort)@[p.(puinst)]) ->
  query_fuel_bound wfΣ guards
    (task_type Γ (case_result_type ci md id p p.(pindices) c) p.(psort)) ->
  query_fuel_bound wfΣ guards (task_neutral Γ (tCase ci p c brs) hint).
Proof.
  intros declared relevance constraints inductive sorts forms
    [sourceFuel [sourceHead sourceSuccess]] [argsFuel [args argsSuccess]]
    [contextFuel [context contextSuccess]] [returnFuel [returnType returnSuccess]]
    [branchesFuel [branches branchesSuccess]] [storedFuel storedSuccess]
    [scrutineeFuel [scrutinee scrutineeSuccess]] [resultFuel [result resultSuccess]].
  destruct (run_original_neutral_complete wfΣ guards sourceFuel Γ
    (tCase ci p c brs) sourceHead original sourceSuccess) as [sourceNeutral sourceCache].
  pose (fuel := (sourceFuel + argsFuel + contextFuel + returnFuel + branchesFuel +
    storedFuel + scrutineeFuel + resultFuel)%nat).
  assert (sourceLater : original_neutral (run_normalization wfΣ guards fuel)
    Γ (tCase ci p c brs) = Some sourceNeutral).
  { eapply original_neutral_extends; [|exact sourceCache].
    apply run_normalization_extends. unfold fuel. lia. }
  pose proof (run_normalization_extends wfΣ guards argsFuel fuel ltac:(unfold fuel; lia)
    _ _ argsSuccess) as argsLater.
  pose proof (run_normalization_extends wfΣ guards contextFuel fuel ltac:(unfold fuel; lia)
    _ _ contextSuccess) as contextLater.
  pose proof (run_normalization_extends wfΣ guards returnFuel fuel ltac:(unfold fuel; lia)
    _ _ returnSuccess) as returnLater.
  pose proof (run_normalization_extends wfΣ guards branchesFuel fuel ltac:(unfold fuel; lia)
    _ _ branchesSuccess) as branchesLater.
  pose proof (type_head_fuel_extends wfΣ guards _ _ _ storedFuel fuel
    ltac:(unfold fuel; lia) storedSuccess) as storedLater.
  pose proof (run_normalization_extends wfΣ guards scrutineeFuel fuel ltac:(unfold fuel; lia)
    _ _ scrutineeSuccess) as scrutineeLater.
  pose proof (run_normalization_extends wfΣ guards resultFuel fuel ltac:(unfold fuel; lia)
    _ _ resultSuccess) as resultLater.
  apply (query_fuel_bound_of_success wfΣ guards _ (Datatypes.S fuel)).
  change (normalize_neutral guards (run_normalization wfΣ guards fuel)
    Γ (tCase ci p c brs) hint <> None).
  cbn [normalize_neutral isFixApp PCUICAstUtils.head].
  eapply (normalize_case_neutral_relevant_success
    (run_normalization wfΣ guards fuel) Γ ci p c brs md id nI sr nc Tc src nTc
    sourceNeutral storedType reference referenceType);
    [exact declared|exact relevance|exact constraints|exact inductive|exact sorts|exact forms|
      exact sourceLater| |exact storedLater| |].
  - apply normalize_case_components_success.
    + rw argsLater. discriminate.
    + rw contextLater. discriminate.
    + rw returnLater. discriminate.
    + rw branchesLater. discriminate.
  - rw scrutineeLater. discriminate.
  - rw resultLater. discriminate.
Defined.

Lemma computational_neutral_term_fuel Γ t u A A' nA s
    (typeRed : deep_red_type Σ Γ A A' s)
    (typeNormal : deep_type_whnf Σ Γ A' nA s)
    n T S nT (reference : deep_neutral Σ Γ u n T S)
    (typeReference : deep_type Σ Γ T nT S) :
  Sort.is_sprop s = false -> whred Σ Γ t u ->
  normal_sort_eqb Σ s S = true -> normal_form_eqb Σ nA nT = true ->
  (match A' with tProd _ _ _ _ _ => False | _ => True end) ->
  (forall i ui args md id, A' = tInd i ui args ->
    declared_inductive Σ i md id -> eta_record id = false) ->
  query_fuel_bound wfΣ guards (task_head Γ t) ->
  query_fuel_bound wfΣ guards (task_neutral Γ u s) ->
  query_fuel_bound wfΣ guards
    (task_term Γ t A nA s (dn_type_red Σ Γ A A' nA s typeRed typeNormal)).
Proof.
  intros nonproof red sorts forms nonproduct nonrecord
    [headFuel [head headSuccess]] [neutralFuel [result neutralSuccess]].
  pose (fuel := (headFuel + neutralFuel)%nat).
  pose proof (run_normalization_extends wfΣ guards headFuel fuel ltac:(unfold fuel; lia)
    _ _ headSuccess) as headLater.
  pose proof (run_normalization_extends wfΣ guards neutralFuel fuel ltac:(unfold fuel; lia)
    _ _ neutralSuccess) as neutralLater.
  pose (neutral := PCUICDeepNormalDeterminism.normal_derivation_neutral_whne reference).
  assert (endpoint : head.(head_term) = u).
  { eapply run_normalization_head_endpoint;
      [exact red|apply dn_whnf_ne; exact neutral|exact headLater]. }
  assert (succeeds : normalize_nonproof_term wfΣ guards
    (run_normalization wfΣ guards fuel) Γ t A nA s
    (dn_type_red Σ Γ A A' nA s typeRed typeNormal) nonproof <> None).
  { unfold normalize_nonproof_term. cbn [type_head normalized_type_head_certificate].
    rw headLater. destruct head as [v reduction normal cache]. cbn in endpoint |- *.
    subst v.
    pose proof (normalize_term_head_neutral_computational_success
      (run_normalization wfΣ guards fuel) Γ u A' nA s typeNormal normal
      n T S nT reference typeReference result neutral sorts forms nonproduct nonrecord neutralLater)
      as complete.
    destruct (normalize_term_head wfΣ guards (run_normalization wfΣ guards fuel)
      Γ u A' nA s typeNormal normal) as [[nf cert]|]; [discriminate|contradiction]. }
  apply (query_fuel_bound_of_success wfΣ guards _ (Datatypes.S fuel)).
  destruct s; [discriminate nonproof| |].
  all: assert (canonical : nonproof = eq_refl) by (apply UIP_dec; decide equality).
  all: rw canonical in succeeds; exact succeeds.
Defined.
End NeutralFuel.
