(* Distributed under the terms of the MIT license. *)
(** * Fuel for deep term normalization *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICLiftSubst PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalFormEquality.
From MetaRocq.SafeChecker Require Import PCUICNormalization PCUICNormalizationProperties
  PCUICNormalizationCompleteness PCUICNormalizationFuel PCUICNormalizationHeadFuel PCUICNormalizationTypeFuel.
From MetaRocq.PCUIC.Conversion Require PCUICDeepNormalDeterminism.
From MetaRocq.SafeChecker Require Import TemplateAnnotationSearch.
From Stdlib Require Import ssreflect ssrbool Eqdep_dec.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section TermFuel.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

(** The last application annotation determines a spine's result type.
    Normalizing its arguments does not change that type. *)
Lemma computational_spine_result_type Γ h T args n A
    (reference : deep_spine Σ Γ h T args n A) :
  forall m B, deep_spine Σ Γ h T args m B -> B = A.
Proof.
  induction args in h, T, n, A, reference |- *.
  - intros m B other. depelim reference. depelim other. reflexivity.
  - intros m B other. depelim reference. depelim other.
    eapply IHargs; eassumption.
Qed.

(** Every computational term certificate contains enough information to
    reconstruct a normalization of its stored type. *)
Definition normal_type_certificate_statement j : Type :=
  match j with
  | nj_normal Γ _ _ A nA s => deep_type Σ Γ A nA s
  | nj_normal_whnf Γ _ _ A nA s => deep_type_whnf Σ Γ A nA s
  | _ => unit
  end.

Lemma computational_normal_type_certificate j (cert : normal_derivation Σ j) :
  normal_type_certificate_statement j.
Proof.
  induction cert; cbn [normal_type_certificate_statement] in *; try exact tt.
  all: eauto using dn_type_red, dn_type_prod.
  all: econstructor; eassumption.
Defined.

(** Function eta expansion uses the domain and codomain certificates already
    stored in the normalized type. The body call needs its own recursive bound;
    no typing or normalization assumption is required for this step. *)
Lemma function_term_fuel Γ t f T na sa sb A B S nA nB
    (sorted : wf_sort Σ S) (relevance : isSortRel sa na.(binder_relevance))
    (equal : normal_sort_eqb Σ S (Sort.sort_of_product sa sb) = true)
    (domain : deep_type Σ Γ A nA sa)
    (codomain : deep_type Σ (Γ ,, vass na sa A) B nB sb)
    (typeRed : deep_red_type Σ Γ T (tProd na sa sb A B) S) :
  whred Σ Γ t f -> whnf Σ Γ f ->
  query_fuel_bound wfΣ guards (task_head Γ t) ->
  query_fuel_bound wfΣ guards
    (task_term (Γ ,, vass na sa A)
      (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 f) (tRel 0))
      B nB sb codomain) ->
  query_fuel_bound wfΣ guards
    (task_term Γ t T (nfProd na.(binder_relevance) sa sb nA nB) S
      (dn_type_red Σ Γ T (tProd na sa sb A B) _ S typeRed
        (dn_type_prod Σ Γ na sa sb A B S nA nB sorted relevance equal domain codomain))).
Proof.
  intros red normal [headFuel [head headSuccess]] [bodyFuel [body bodySuccess]].
  pose (fuel := (headFuel + bodyFuel)%nat).
  pose proof (run_normalization_extends wfΣ guards headFuel fuel ltac:(unfold fuel; lia)
    _ _ headSuccess) as headLater.
  pose proof (run_normalization_extends wfΣ guards bodyFuel fuel ltac:(unfold fuel; lia)
    _ _ bodySuccess) as bodyLater.
  assert (endpoint : head.(head_term) = f).
  { eapply run_normalization_head_endpoint; [exact red|exact normal|exact headLater]. }
  apply (query_fuel_bound_of_success wfΣ guards _ (Datatypes.S fuel)).
  destruct S as [| |u]; [discriminate| |].
  all: change (normalize_term wfΣ guards (run_normalization wfΣ guards fuel)
    Γ t T (nfProd na.(binder_relevance) sa sb nA nB) _
      (dn_type_red Σ Γ T (tProd na sa sb A B) _ _ typeRed
        (dn_type_prod Σ Γ na sa sb A B _ nA nB sorted relevance equal domain codomain)) <> None).
  all: cbn [normalize_term normalize_nonproof_term type_head normalized_type_head_certificate].
  all: rw headLater.
  all: destruct head as [v reduction computed cache]; cbn [head_term] in endpoint |- *;
    subst v.
  all: cbn [normalize_term_head normalize_term_head_certificate normalize_term_function].
  all: unfold normalize_term_function; rw bodyLater; destruct body; discriminate.
Defined.
Lemma normalize_term_cofix_success (worker : normalization_worker (Σ := Σ))
    Γ ds idx decl args i u params md id nI s
    (declared : declared_inductive Σ i md id) (noteta : eta_record id = false)
    (hI : deep_type_whnf Σ Γ (tInd i u params) nI s)
    nargs T nT sT (reference : deep_spine Σ Γ (tCoFix ds idx) decl.(dtype) args nargs T)
    (referenceType : deep_type Σ Γ T nT sT) :
  nth_error ds idx = Some decl -> cofix_guard Σ Γ ds -> wf_cofixpoint Σ ds ->
  normal_form_eqb Σ nI nT = true ->
  worker (task_mfix Γ (fix_context ds) ds) <> None ->
  worker (task_spine Γ (tCoFix ds idx) decl.(dtype) args s) <> None ->
  worker (task_type Γ T s) <> None ->
  normalize_term_cofix guards worker Γ ds idx args i u params md id nI s declared noteta hI <> None.
Proof.
  intros selected guarded wellformed forms definitions spine result.
  unfold normalize_term_cofix.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (nth_error ds idx) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_not_none with (next := fn0) (observed := Some decl);
      [exact selected|intro evidenceSelected]
    end
  end.
  cbn beta iota zeta. destruct (guards CoFix Γ ds); [|contradiction].
  apply verified_not_none; [exact wellformed|intro wfWitness].
  destruct (worker (task_mfix Γ (fix_context ds) ds)) as [[nds hds]|]; [|contradiction].
  destruct (worker (task_spine Γ (tCoFix ds idx) decl.(dtype) args s))
    as [[margs [B hspine]]|]; [|contradiction].
  pose proof (computational_spine_result_type Γ (tCoFix ds idx) decl.(dtype)
    args nargs T reference margs B hspine) as endpoint. subst B.
  destruct (worker (task_type Γ T s)) as [[mT hT]|]; [|contradiction].
  apply verified_not_none; [|intro typeWitness; discriminate].
  eapply normal_form_eqb_trans; [exact forms|].
  exact (PCUICDeepNormalDeterminism.deep_type_unique wfΣ referenceType hT).1.
Qed.

Lemma normalize_term_head_cofix_success (worker : normalization_worker (Σ := Σ))
    Γ ds idx decl args i u params md id nI s
    (hI : deep_type_whnf Σ Γ (tInd i u params) nI s)
    (normal : whnf Σ Γ (mkApps (tCoFix ds idx) args))
    nargs T nT sT (reference : deep_spine Σ Γ (tCoFix ds idx) decl.(dtype) args nargs T)
    (referenceType : deep_type Σ Γ T nT sT) :
  declared_inductive Σ i md id -> eta_record id = false ->
  nth_error ds idx = Some decl -> cofix_guard Σ Γ ds -> wf_cofixpoint Σ ds ->
  normal_form_eqb Σ nI nT = true ->
  worker (task_mfix Γ (fix_context ds) ds) <> None ->
  worker (task_spine Γ (tCoFix ds idx) decl.(dtype) args s) <> None ->
  worker (task_type Γ T s) <> None ->
  normalize_term_head wfΣ guards worker Γ (mkApps (tCoFix ds idx) args)
    (tInd i u params) nI s hI normal <> None.
Proof.
  intros declared noteta selected guarded wellformed forms definitions spine result.
  depelim hI.
  - destruct (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d)) as [sameMd sameId].
    subst mdecl idecl.
    cbn [normalize_term_head normalize_term_head_certificate].
    unfold normalize_term_ind.
    lazymatch goal with |- ?F ?witness <> None =>
      let abstracted := eval pattern (eta_record id) at 1 in F in
      lazymatch abstracted with ?fn0 ?input0 =>
        eapply observed_not_none with (next := fn0) (observed := false);
        [exact noteta|intro evidenceEta]
      end
    end.
    cbn beta iota zeta.
    induction args using rev_ind.
    all: try destruct x.
    all: rw ?mkApps_app; cbn [mkApps mkApp].
    all: unfold normalize_term_ind_other.
    all: lazymatch type of reference with deep_spine _ _ _ _ ?arguments _ _ =>
      lazymatch goal with |- ?F ?witness <> None =>
        lazymatch F with context [decompose_app ?term] =>
          let abstracted := eval pattern (decompose_app term) at 1 in F in
          lazymatch abstracted with ?fn0 ?input0 =>
            eapply observed_not_none with (next := fn0) (observed := (tCoFix ds idx, arguments));
            [unfold decompose_app; cbn [decompose_app_rec];
              rw ?decompose_app_rec_mkApps; cbn [decompose_app_rec]; rw ?app_nil_r; reflexivity|intro evidence]
          end
        end
      end
    end.
    all: cbn beta iota zeta.
    all: apply (transport_option_not_none (fun t =>
      {n & deep_normal_whnf Σ Γ t n (tInd i u params) (nfInd i (normal_instance u) nargs) s})).
    all: eapply normalize_term_cofix_success; eassumption.
  - pose proof (PCUICDeepNormalDeterminism.whne_not_value_former _ _ hI1) as impossible.
    discriminate impossible.
Qed.

Lemma cofix_term_fuel Γ t A ds idx decl args i u params md id nI s
    (typeRed : deep_red_type Σ Γ A (tInd i u params) s)
    (hI : deep_type_whnf Σ Γ (tInd i u params) nI s)
    nargs T nT sT (reference : deep_spine Σ Γ (tCoFix ds idx) decl.(dtype) args nargs T)
    (referenceType : deep_type Σ Γ T nT sT) :
  declared_inductive Σ i md id -> eta_record id = false ->
  nth_error ds idx = Some decl -> cofix_guard Σ Γ ds -> wf_cofixpoint Σ ds ->
  normal_form_eqb Σ nI nT = true -> whred Σ Γ t (mkApps (tCoFix ds idx) args) ->
  query_fuel_bound wfΣ guards (task_head Γ t) ->
  query_fuel_bound wfΣ guards (task_mfix Γ (fix_context ds) ds) ->
  query_fuel_bound wfΣ guards (task_spine Γ (tCoFix ds idx) decl.(dtype) args s) ->
  query_fuel_bound wfΣ guards (task_type Γ T s) ->
  query_fuel_bound wfΣ guards
    (task_term Γ t A nI s (dn_type_red Σ Γ A (tInd i u params) nI s typeRed hI)).
Proof.
  intros declared noteta selected guarded wellformed forms red
    [headFuel [head headSuccess]] [definitionsFuel [definitions definitionsSuccess]]
    [spineFuel [spine spineSuccess]] [resultFuel [result resultSuccess]].
  pose (fuel := (headFuel + definitionsFuel + spineFuel + resultFuel)%nat).
  pose proof (run_normalization_extends wfΣ guards headFuel fuel ltac:(unfold fuel; lia)
    _ _ headSuccess) as headLater.
  pose proof (run_normalization_extends wfΣ guards definitionsFuel fuel ltac:(unfold fuel; lia)
    _ _ definitionsSuccess) as definitionsLater.
  pose proof (run_normalization_extends wfΣ guards spineFuel fuel ltac:(unfold fuel; lia)
    _ _ spineSuccess) as spineLater.
  pose proof (run_normalization_extends wfΣ guards resultFuel fuel ltac:(unfold fuel; lia)
    _ _ resultSuccess) as resultLater.
  assert (endpoint : head.(head_term) = mkApps (tCoFix ds idx) args).
  { eapply run_normalization_head_endpoint;
      [exact red|apply dn_whnf_cofix_app|exact headLater]. }
  apply (query_fuel_bound_of_success wfΣ guards _ (Datatypes.S fuel)).
  destruct s as [| |level]; [discriminate| |].
  all: change (normalize_nonproof_term wfΣ guards (run_normalization wfΣ guards fuel)
    Γ t A nI _ (dn_type_red Σ Γ A (tInd i u params) nI _ typeRed hI) eq_refl <> None).
  all: unfold normalize_nonproof_term; cbn [type_head normalized_type_head_certificate].
  all: rw headLater.
  all: destruct head as [v reduction normal cache]; cbn in endpoint |- *; subst v.
  all: pose proof (normalize_term_head_cofix_success (run_normalization wfΣ guards fuel)
    Γ ds idx decl args i u params md id nI _ hI normal nargs T nT sT reference referenceType
    declared noteta selected guarded wellformed forms
    ltac:(rw definitionsLater; discriminate) ltac:(rw spineLater; discriminate)
    ltac:(rw resultLater; discriminate)) as succeeds.
  all: destruct (normalize_term_head wfΣ guards (run_normalization wfΣ guards fuel)
    Γ (mkApps (tCoFix ds idx) args) (tInd i u params) nI _ hI normal)
    as [[nf cert]|]; [discriminate|contradiction].
Defined.

Lemma normalize_term_head_record_success (worker : normalization_worker (Σ := Σ))
    Γ t i u params md id cd nI s
    (hI : deep_type_whnf Σ Γ (tInd i u params) nI s)
    (normal : whnf Σ Γ t) :
  declared_constructor Σ (i, 0) md id cd -> eta_record id = true ->
  worker (task_args Γ (params ++ record_projections i md id u params t)
    (List.rev (cstr_telescope i md cd u))) <> None ->
  normalize_term_head wfΣ guards worker Γ t (tInd i u params) nI s hI normal <> None.
Proof.
  intros constructor eta arguments. depelim hI.
  - destruct (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) (proj1 constructor))
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d)) as [sameMd sameId].
    subst mdecl idecl.
    assert (lookup : lookup_constructor Σ i 0 = Some (md, id, cd)).
    { apply (declared_constructor_lookup_gen (id := (i, 0))).
      exact (declared_constructor_to_gen (P := lift_typing typing) (wfΣ := wfΣ) constructor). }
    cbn [normalize_term_head normalize_term_head_certificate]. unfold normalize_term_ind.
    lazymatch goal with |- ?F ?witness <> None =>
      let abstracted := eval pattern (eta_record id) at 1 in F in
      lazymatch abstracted with ?fn0 ?input0 =>
        eapply observed_not_none with (next := fn0) (observed := true);
        [exact eta|intro evidenceEta]
      end
    end.
    cbn beta iota zeta.
    lazymatch goal with |- ?F ?witness <> None =>
      let abstracted := eval pattern (lookup_constructor Σ i 0) at 1 in F in
      lazymatch abstracted with ?fn0 ?input0 =>
        eapply observed_not_none with (next := fn0) (observed := Some (md, id, cd));
        [exact lookup|intro evidence]
      end
    end.
    cbn beta iota zeta.
    destruct (worker (task_args Γ (params ++ record_projections i md id u params t)
      (List.rev (cstr_telescope i md cd u)))) as [[recordArgs hargs]|]; [discriminate|contradiction].
  - pose proof (PCUICDeepNormalDeterminism.whne_not_value_former _ _ hI1) as impossible.
    discriminate impossible.
Qed.

Lemma record_term_fuel Γ t f A i u params md id cd nI s
    (typeRed : deep_red_type Σ Γ A (tInd i u params) s)
    (hI : deep_type_whnf Σ Γ (tInd i u params) nI s) :
  declared_constructor Σ (i, 0) md id cd -> eta_record id = true ->
  whred Σ Γ t f -> whnf Σ Γ f ->
  query_fuel_bound wfΣ guards (task_head Γ t) ->
  query_fuel_bound wfΣ guards (task_args Γ (params ++ record_projections i md id u params f)
    (List.rev (cstr_telescope i md cd u))) ->
  query_fuel_bound wfΣ guards
    (task_term Γ t A nI s (dn_type_red Σ Γ A (tInd i u params) nI s typeRed hI)).
Proof.
  intros constructor eta red normal [headFuel [head headSuccess]]
    [argumentsFuel [arguments argumentsSuccess]].
  pose (fuel := (headFuel + argumentsFuel)%nat).
  pose proof (run_normalization_extends wfΣ guards headFuel fuel ltac:(unfold fuel; lia)
    _ _ headSuccess) as headLater.
  pose proof (run_normalization_extends wfΣ guards argumentsFuel fuel ltac:(unfold fuel; lia)
    _ _ argumentsSuccess) as argumentsLater.
  assert (endpoint : head.(head_term) = f).
  { eapply run_normalization_head_endpoint; [exact red|exact normal|exact headLater]. }
  apply (query_fuel_bound_of_success wfΣ guards _ (Datatypes.S fuel)).
  destruct s as [| |level]; [discriminate| |].
  all: change (normalize_nonproof_term wfΣ guards (run_normalization wfΣ guards fuel)
    Γ t A nI _ (dn_type_red Σ Γ A (tInd i u params) nI _ typeRed hI) eq_refl <> None).
  all: unfold normalize_nonproof_term; cbn [type_head normalized_type_head_certificate].
  all: rw headLater.
  all: destruct head as [v reduction headNormal cache]; cbn in endpoint |- *; subst v.
  all: pose proof (normalize_term_head_record_success (run_normalization wfΣ guards fuel)
    Γ f i u params md id cd nI _ hI headNormal constructor eta
    ltac:(rw argumentsLater; discriminate)) as succeeds.
  all: destruct (normalize_term_head wfΣ guards (run_normalization wfΣ guards fuel)
    Γ f (tInd i u params) nI _ hI headNormal) as [[nf cert]|]; [discriminate|contradiction].
Defined.

Lemma normalize_term_head_constructor_success (worker : normalization_worker (Σ := Σ))
    Γ i k u args md id cd v params nI s
    (hI : deep_type_whnf Σ Γ (tInd i v params) nI s)
    (normal : whnf Σ Γ (tConstruct i k u args)) nT sT
    (referenceType : deep_type Σ Γ (cstr_node_type i md cd u args) nT sT) :
  declared_constructor Σ (i, k) md id cd -> consistent_instance_ext Σ md.(ind_universes) u ->
  eta_record id = false -> normal_form_eqb Σ nI nT = true ->
  worker (task_args Γ args (List.rev (cstr_telescope i md cd u))) <> None ->
  worker (task_type Γ (cstr_node_type i md cd u args) s) <> None ->
  normalize_term_head wfΣ guards worker Γ (tConstruct i k u args)
    (tInd i v params) nI s hI normal <> None.
Proof.
  intros constructor instance noteta forms arguments result. depelim hI.
  - destruct (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) (proj1 constructor))
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d)) as [sameMd sameId].
    subst mdecl idecl.
    assert (lookup : lookup_constructor Σ i k = Some (md, id, cd)).
    { apply (declared_constructor_lookup_gen (id := (i, k))).
      exact (declared_constructor_to_gen (P := lift_typing typing) (wfΣ := wfΣ) constructor). }
    cbn [normalize_term_head normalize_term_head_certificate]. unfold normalize_term_ind.
    lazymatch goal with |- ?F ?witness <> None =>
      let abstracted := eval pattern (eta_record id) at 1 in F in
      lazymatch abstracted with ?fn0 ?input0 =>
        eapply observed_not_none with (next := fn0) (observed := false);
        [exact noteta|intro evidenceEta]
      end
    end.
    cbn beta iota zeta. destruct (Classes.eq_dec i i); [|contradiction].
    lazymatch goal with |- ?F ?witness <> None =>
      let abstracted := eval pattern (lookup_constructor Σ i k) at 1 in F in
      lazymatch abstracted with ?fn0 ?input0 =>
        eapply observed_not_none with (next := fn0) (observed := Some (md, id, cd));
        [exact lookup|intro evidence]
      end
    end.
    cbn beta iota zeta. destruct (instance_dec (Σ := Σ) md.(ind_universes) u); [|contradiction].
    apply verified_not_none; [rw noteta; reflexivity|intro etaWitness].
    destruct (worker (task_args Γ args (List.rev (cstr_telescope i md cd u))))
      as [[constructorArgs hargs]|]; [|contradiction].
    destruct (worker (task_type Γ (cstr_node_type i md cd u args) s))
      as [[mT hT]|]; [|contradiction].
    apply verified_not_none; [|intro typeWitness; discriminate].
    eapply normal_form_eqb_trans; [exact forms|].
    exact (PCUICDeepNormalDeterminism.deep_type_unique wfΣ referenceType hT).1.
  - pose proof (PCUICDeepNormalDeterminism.whne_not_value_former _ _ hI1) as impossible.
    discriminate impossible.
Qed.

Lemma constructor_term_fuel Γ t A i k u args md id cd v params nI s
    (typeRed : deep_red_type Σ Γ A (tInd i v params) s)
    (hI : deep_type_whnf Σ Γ (tInd i v params) nI s) nT sT
    (referenceType : deep_type Σ Γ (cstr_node_type i md cd u args) nT sT) :
  declared_constructor Σ (i, k) md id cd -> consistent_instance_ext Σ md.(ind_universes) u ->
  eta_record id = false -> normal_form_eqb Σ nI nT = true ->
  whred Σ Γ t (tConstruct i k u args) ->
  query_fuel_bound wfΣ guards (task_head Γ t) ->
  query_fuel_bound wfΣ guards (task_args Γ args (List.rev (cstr_telescope i md cd u))) ->
  query_fuel_bound wfΣ guards (task_type Γ (cstr_node_type i md cd u args) s) ->
  query_fuel_bound wfΣ guards
    (task_term Γ t A nI s (dn_type_red Σ Γ A (tInd i v params) nI s typeRed hI)).
Proof.
  intros constructor instance noteta forms red [headFuel [head headSuccess]]
    [argumentsFuel [arguments argumentsSuccess]] [resultFuel [result resultSuccess]].
  pose (fuel := (headFuel + argumentsFuel + resultFuel)%nat).
  pose proof (run_normalization_extends wfΣ guards headFuel fuel ltac:(unfold fuel; lia)
    _ _ headSuccess) as headLater.
  pose proof (run_normalization_extends wfΣ guards argumentsFuel fuel ltac:(unfold fuel; lia)
    _ _ argumentsSuccess) as argumentsLater.
  pose proof (run_normalization_extends wfΣ guards resultFuel fuel ltac:(unfold fuel; lia)
    _ _ resultSuccess) as resultLater.
  assert (endpoint : head.(head_term) = tConstruct i k u args).
  { eapply run_normalization_head_endpoint;
      [exact red|apply dn_whnf_construct|exact headLater]. }
  apply (query_fuel_bound_of_success wfΣ guards _ (Datatypes.S fuel)).
  destruct s as [| |level]; [discriminate| |].
  all: change (normalize_nonproof_term wfΣ guards (run_normalization wfΣ guards fuel)
    Γ t A nI _ (dn_type_red Σ Γ A (tInd i v params) nI _ typeRed hI) eq_refl <> None).
  all: unfold normalize_nonproof_term; cbn [type_head normalized_type_head_certificate].
  all: rw headLater.
  all: destruct head as [node reduction normal cache]; cbn in endpoint |- *; subst node.
  all: pose proof (normalize_term_head_constructor_success (run_normalization wfΣ guards fuel)
    Γ i k u args md id cd v params nI _ hI normal nT sT referenceType
    constructor instance noteta forms ltac:(rw argumentsLater; discriminate)
    ltac:(rw resultLater; discriminate)) as succeeds.
  all: destruct (normalize_term_head wfΣ guards (run_normalization wfΣ guards fuel)
    Γ (tConstruct i k u args) (tInd i v params) nI _ hI normal)
    as [[nf cert]|]; [discriminate|contradiction].
Defined.

(** The entry point must use the certificate returned by its type query.
    Comparing that certificate with the reference type transfers the cache
    checks without requiring equality of certificate objects. *)
Lemma constructor_entry_fuel Γ t A i k u args md id cd v params nI s
    (typeRed : deep_red_type Σ Γ A (tInd i v params) s)
    (hI : deep_type_whnf Σ Γ (tInd i v params) nI s) nT sT
    (referenceType : deep_type Σ Γ (cstr_node_type i md cd u args) nT sT) :
  declared_constructor Σ (i, k) md id cd -> consistent_instance_ext Σ md.(ind_universes) u ->
  eta_record id = false -> normal_form_eqb Σ nI nT = true ->
  whred Σ Γ t (tConstruct i k u args) ->
  query_fuel_bound wfΣ guards (task_type Γ A s) ->
  query_fuel_bound wfΣ guards (task_head Γ t) ->
  query_fuel_bound wfΣ guards (task_args Γ args (List.rev (cstr_telescope i md cd u))) ->
  query_fuel_bound wfΣ guards (task_type Γ (cstr_node_type i md cd u args) s) ->
  {fuel : nat & normalize_with_fuel wfΣ guards fuel Γ t A s <> None}.
Proof.
  intros constructor instance noteta forms red [typeFuel [[mI cache] typeSuccess]]
    head arguments result.
  pose proof (PCUICDeepNormalDeterminism.deep_type_unique wfΣ
    (dn_type_red Σ Γ A (tInd i v params) nI s typeRed hI) cache).1 as cacheForms.
  depelim cache.
  pose proof (PCUICDeepNormalDeterminism.normal_derivation_determinism wfΣ _ typeRed
    _ _ cache1) as endpoint. subst A'.
  assert (computedForms : normal_form_eqb Σ mI nT = true).
  { eapply normal_form_eqb_trans; [apply normal_form_eqb_sym; exact cacheForms|exact forms]. }
  destruct (constructor_term_fuel Γ t A i k u args md id cd v params mI s cache1 cache2
    nT sT referenceType constructor instance noteta computedForms red head arguments result)
    as [termFuel [[nf cert] termSuccess]].
  exists (Nat.max typeFuel termFuel).
  rw (normalize_with_fuel_combine wfΣ guards typeFuel termFuel Γ t A s mI
    (dn_type_red Σ Γ A (tInd i v params) mI s cache1 cache2) nf cert typeSuccess termSuccess).
  discriminate.
Defined.

Lemma record_entry_fuel Γ t f A i u params md id cd nI s
    (typeRed : deep_red_type Σ Γ A (tInd i u params) s)
    (hI : deep_type_whnf Σ Γ (tInd i u params) nI s) :
  declared_constructor Σ (i, 0) md id cd -> eta_record id = true ->
  whred Σ Γ t f -> whnf Σ Γ f ->
  query_fuel_bound wfΣ guards (task_type Γ A s) ->
  query_fuel_bound wfΣ guards (task_head Γ t) ->
  query_fuel_bound wfΣ guards (task_args Γ (params ++ record_projections i md id u params f)
    (List.rev (cstr_telescope i md cd u))) ->
  {fuel : nat & normalize_with_fuel wfΣ guards fuel Γ t A s <> None}.
Proof.
  intros constructor eta red normal [typeFuel [[mI cache] typeSuccess]] head arguments.
  depelim cache.
  pose proof (PCUICDeepNormalDeterminism.normal_derivation_determinism wfΣ _ typeRed
    _ _ cache1) as endpoint. subst A'.
  destruct (record_term_fuel Γ t f A i u params md id cd mI s cache1 cache2
    constructor eta red normal head arguments) as [termFuel [[nf cert] termSuccess]].
  exists (Nat.max typeFuel termFuel).
  rw (normalize_with_fuel_combine wfΣ guards typeFuel termFuel Γ t A s mI
    (dn_type_red Σ Γ A (tInd i u params) mI s cache1 cache2) nf cert typeSuccess termSuccess).
  discriminate.
Defined.

Lemma cofix_entry_fuel Γ t A ds idx decl args i u params md id nI s
    (typeRed : deep_red_type Σ Γ A (tInd i u params) s)
    (hI : deep_type_whnf Σ Γ (tInd i u params) nI s)
    nargs T nT sT (reference : deep_spine Σ Γ (tCoFix ds idx) decl.(dtype) args nargs T)
    (referenceType : deep_type Σ Γ T nT sT) :
  declared_inductive Σ i md id -> eta_record id = false ->
  nth_error ds idx = Some decl -> cofix_guard Σ Γ ds -> wf_cofixpoint Σ ds ->
  normal_form_eqb Σ nI nT = true -> whred Σ Γ t (mkApps (tCoFix ds idx) args) ->
  query_fuel_bound wfΣ guards (task_type Γ A s) ->
  query_fuel_bound wfΣ guards (task_head Γ t) ->
  query_fuel_bound wfΣ guards (task_mfix Γ (fix_context ds) ds) ->
  query_fuel_bound wfΣ guards (task_spine Γ (tCoFix ds idx) decl.(dtype) args s) ->
  query_fuel_bound wfΣ guards (task_type Γ T s) ->
  {fuel : nat & normalize_with_fuel wfΣ guards fuel Γ t A s <> None}.
Proof.
  intros declared noteta selected guarded wellformed forms red
    [typeFuel [[mI cache] typeSuccess]] head definitions spine result.
  pose proof (PCUICDeepNormalDeterminism.deep_type_unique wfΣ
    (dn_type_red Σ Γ A (tInd i u params) nI s typeRed hI) cache).1 as cacheForms.
  depelim cache.
  pose proof (PCUICDeepNormalDeterminism.normal_derivation_determinism wfΣ _ typeRed
    _ _ cache1) as endpoint. subst A'.
  assert (computedForms : normal_form_eqb Σ mI nT = true).
  { eapply normal_form_eqb_trans; [apply normal_form_eqb_sym; exact cacheForms|exact forms]. }
  destruct (cofix_term_fuel Γ t A ds idx decl args i u params md id mI s cache1 cache2
    nargs T nT sT reference referenceType declared noteta selected guarded wellformed
    computedForms red head definitions spine result) as [termFuel [[nf cert] termSuccess]].
  exists (Nat.max typeFuel termFuel).
  rw (normalize_with_fuel_combine wfΣ guards typeFuel termFuel Γ t A s mI
    (dn_type_red Σ Γ A (tInd i u params) mI s cache1 cache2) nf cert typeSuccess termSuccess).
  discriminate.
Defined.

Lemma function_entry_fuel Γ t f T na sa sb A B S
    (typeRed : deep_red_type Σ Γ T (tProd na sa sb A B) S) :
  whred Σ Γ t f -> whnf Σ Γ f ->
  query_fuel_bound wfΣ guards (task_type Γ T S) ->
  query_fuel_bound wfΣ guards (task_head Γ t) ->
  (forall mB (hB : deep_type Σ (Γ ,, vass na sa A) B mB sb),
    query_fuel_bound wfΣ guards
      (task_term (Γ ,, vass na sa A)
        (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 f) (tRel 0)) B mB sb hB)) ->
  {fuel : nat & normalize_with_fuel wfΣ guards fuel Γ t T S <> None}.
Proof.
  intros red normal [typeFuel [[mT cache] typeSuccess]] head body.
  depelim cache.
  pose proof (PCUICDeepNormalDeterminism.normal_derivation_determinism wfΣ _ typeRed
    _ _ cache1) as endpoint. subst A'. depelim cache2.
  - destruct (function_term_fuel Γ t f T na sa sb A B S nA nB w e e0
      cache2_1 cache2_2 cache1 red normal head (body _ cache2_2))
      as [termFuel [[nf cert] termSuccess]].
    exists (Nat.max typeFuel termFuel).
    rw (normalize_with_fuel_combine wfΣ guards typeFuel termFuel Γ t T S _ _ nf cert
      typeSuccess termSuccess). discriminate.
  - pose proof (PCUICDeepNormalDeterminism.whne_not_value_former _ _ cache2_1) as impossible.
    discriminate impossible.
Defined.

End TermFuel.
