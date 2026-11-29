(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import Lia ssreflect.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PElim Require Import PElimTyping PElimTypingProperties
  PElimAnnotatedSpine PElimWeakening PElimSubstitution.
From MetaRocq.PElim.Syntax Require Import PElimLiftSubst PElimTelescopeSubstitution.
From MetaRocq.PElim Require Import PElimContextConversion PElimPairedSubstitution.
Import PElimEnvTyping PElimLookup.

Section ComparableSorts.
Context {cf : checker_flags} (scheme : PElimEliminators.induction_hypothesis_scheme) (Σ : global_env_ext).
Local Abbreviation typed := (typing scheme Σ).
Local Abbreviation compared := (convSpec0 scheme
  (typing scheme) Σ).

Lemma compare_sort_super s s' :
  compare_sort Σ Conv s s' -> compare_sort Σ Conv (Sort.super s) (Sort.super s').
Proof.
  intro same.
  apply leq_sort_antisym; apply leq_sort_super, eq_leq_sort; [exact same|now symmetry].
Qed.

Lemma compare_sort_product s t s' t' :
  compare_sort Σ Conv s s' -> compare_sort Σ Conv t t' ->
  compare_sort Σ Conv (Sort.sort_of_product s t) (Sort.sort_of_product s' t').
Proof.
  intros domain codomain.
  apply leq_sort_antisym; apply leq_sort_product_mon; apply eq_leq_sort; auto; now symmetry.
Qed.

(** A comparison at a sort can be read at a sort equal under the constraints. *)
Lemma comparison_at_comparable_sort Γ A B s s' :
  wf_sort Σ s -> wf_sort Σ s' -> compare_sort Σ Conv s s' ->
  compared Γ A B (tSort s) -> compared Γ A B (tSort s').
Proof.
  intros valid valid' sorts comparison.
  pose proof (cumulSpec0_wf_local _ _ _ _ _ _ comparison) as formed.
  eapply conv_Conv with (s := Sort.super s').
  - exact comparison.
  - now apply type_Sort.
  - now apply conv_Sort.
Qed.

Lemma typing_at_comparable_sort Γ A s s' :
  wf_sort Σ s -> wf_sort Σ s' -> compare_sort Σ Conv s s' ->
  typed Γ A (tSort s) -> typed Γ A (tSort s').
Proof.
  intros valid valid' sorts sorted.
  pose proof (typing_wf_local _ _ _ _ _ sorted) as formed.
  eapply type_Conv with (A := tSort s) (s := Sort.super s'); try eassumption.
  - now apply type_Sort.
  - now apply conv_Sort.
Qed.
End ComparableSorts.

Section ContextComparisonWeakening.
Context {cf : checker_flags} (scheme : PElimEliminators.induction_hypothesis_scheme) (Σ : global_env_ext).
Local Abbreviation typed := (typing scheme Σ).
Local Abbreviation typed_with_env := (typing scheme).
Local Abbreviation conversion := (convSpec0 scheme typed_with_env Σ).
Local Abbreviation local := (All_local_env (lift_typing1 typed)).
Context (insert_typing : forall Γ t T, typed Γ t T ->
    typing_insert_pred scheme (Σ := Σ) Γ t T).
Context (insert_comparison : forall Γ t u T, conversion Γ t u T ->
    comparison_insert_pred scheme (Σ := Σ) Γ t u T).

(** Insert a formed context into all three terms of a comparison judgment. *)
Lemma comparison_insert_context base prefix added left right T :
  conversion (prefix ++ base) left right T ->
  local (added ++ base) ->
  conversion (lift_context #|added| 0 prefix ++ added ++ base)
    (lift #|added| #|prefix| left) (lift #|added| #|prefix| right)
    (lift #|added| #|prefix| T).
Proof.
  induction added as [|binder added ih].
  - intros compared formed. cbn [length app]. now rw !lift_zero lift_context_zero.
  - intros compared formed.
    destruct (All_local_env_tip formed) as [tail _].
    pose proof (ih compared tail) as moved.
    pose proof (cumulSpec0_wf_local _ _ _ _ _ _ compared) as source.
    pose proof (wf_local_insert_context _ _ insert_typing base prefix
      (binder :: added) source formed) as destination.
    rw -(lift_context_same_cut #|added| 1 0 prefix) in destination.
    pose proof (insert_comparison _ _ _ _ moved (added ++ base) (lift_context #|added| 0 prefix)
      binder eq_refl destination) as transported.
    rw lift_context_same_cut lift_context_length in transported.
    rw !(simpl_lift _ #|added| #|prefix| 1 #|prefix| ltac:(lia) ltac:(lia)) in transported.
    exact transported.
Qed.
End ContextComparisonWeakening.

Section PairedSpine.
Context {cf : checker_flags} (scheme : PElimEliminators.induction_hypothesis_scheme) (Σ : global_env_ext).
Local Abbreviation typed := (typing scheme Σ).
Local Abbreviation compared := (convSpec0 scheme
  (typing scheme) Σ).
Local Abbreviation conv Γ := (compared Γ).
Local Abbreviation product tel s T := (it_mkProd_or_LetIn (List.rev tel) s T).
Local Abbreviation sort_product tel s := (it_sort_of_prod (List.rev tel) s).

(** Compare two annotated application walks at the types chosen by the left
    telescope. A let changes the residual type without consuming an argument. *)
Inductive app_spine_comparison (Γ : context) (s s' : sort) (T T' : term) :
  context -> context -> list term -> list term -> list term -> list term -> Type :=
| app_spine_comparison_nil σ σ' :
    app_spine_comparison Γ s s' T T' [] [] σ σ' [] []
| app_spine_comparison_ass na na' sd sd' A A' tel tel' σ σ' a a' args args' :
    let domain := subst0 σ A in
    let domain' := subst0 σ' A' in
    let codomain := subst σ 1 (product tel s T) in
    let codomain' := subst σ' 1 (product tel' s' T') in
    eq_binder_annot na na' ->
    compare_sort Σ Conv sd sd' -> wf_sort Σ sd' ->
    compare_sort Σ Conv (sort_product tel s) (sort_product tel' s') ->
    wf_sort Σ (sort_product tel' s') ->
    lift_typing1 typed Γ (j_vass_s na domain sd) ->
    conv Γ domain domain' (tSort sd) ->
    conv (Γ ,, vass na sd domain) codomain codomain' (tSort (sort_product tel s)) ->
    conv Γ a a' domain ->
    app_spine_comparison Γ s s' T T' tel tel' (a :: σ) (a' :: σ') args args' ->
    app_spine_comparison Γ s s' T T' (vass na sd A :: tel) (vass na' sd' A' :: tel')
      σ σ' (a :: args) (a' :: args')
| app_spine_comparison_def na na' sd sd' A A' b b' tel tel' σ σ' args args' :
    let value := subst0 σ b in
    let domain := subst0 σ A in
    let codomain := subst σ 1 (product tel s T) in
    let q := sort_product tel s in
    lift_typing1 typed Γ
      (Judge (Some value) domain (Some sd) (Some na.(binder_relevance))) ->
    typed (Γ ,, vdef na sd value domain) codomain (tSort q) ->
    wf_sort Σ q ->
    app_spine_comparison Γ s s' T T' tel tel' (value :: σ) (subst0 σ' b' :: σ') args args' ->
    app_spine_comparison Γ s s' T T' (vdef na sd b A :: tel) (vdef na' sd' b' A' :: tel')
      σ σ' args args'.

Context (sort_let_subst : forall Γ na sd b A B q,
  typed (Γ ,, vdef na sd b A) B (tSort q) ->
  typed Γ (subst0 [b] B) (tSort q)).

(** Each assumption uses application congruence. Zeta advances the common
    type at a let. The conclusion retains the instantiated left result type. *)
Lemma cumul_app_spine_tel_comparison Γ s s' T T' tel tel' σ σ' args args' f f' :
  app_spine_comparison Γ s s' T T' tel tel' σ σ' args args' ->
  compared Γ f f' (subst0 σ (product tel s T)) ->
  ∑ τ, spine_substitution tel args σ = Some τ ×
    compared Γ
      (mkApps f (app_spine_tel tel s T σ args))
      (mkApps f' (app_spine_tel tel' s' T' σ' args')) (subst0 τ T).
Proof.
  intros walk.
  induction walk as [σ σ'|
    na na' sd sd' A A' tel tel' σ σ' a a' args args' domain domain' codomain codomain'
    names domain_sort right_domain codomain_sort right_codomain left_binder domains codomains values walk ih|
    na na' sd sd' A A' b b' tel tel' σ σ' args args' value domain codomain q
    left_binder sorted q_ok walk ih] in f, f' |- *.
  - intros heads. exists σ. now split.
  - intro heads.
    cbn [List.rev] in heads. rw it_mkProd_or_LetIn_app /= in heads.
    assert (applications : compared Γ
      (tApp na sd (sort_product tel s) domain codomain f a)
      (tApp na' sd' (sort_product tel' s') domain' codomain' f' a')
      (subst0 [a] codomain)).
    { eapply conv_App; eassumption. }
    unfold codomain in applications. rw -(subst_app_simpl [a] σ 0) in applications.
    exact (ih _ _ applications).
  - intro heads.
    cbn [List.rev] in heads. rw it_mkProd_or_LetIn_app /= in heads.
    assert (advanced : compared Γ f f' (subst0 [value] codomain)).
    { eapply conv_Conv; [exact heads|exact (sort_let_subst _ _ _ _ _ _ _ sorted)|].
      eapply conv_zeta with (sB := Sort.super q).
      - exact left_binder.
      - exact sorted.
      - apply type_Sort; [|exact q_ok].
        exact (typing_wf_local _ _ _ _ _ sorted). }
    unfold codomain in advanced. rw -(subst_app_simpl [value] σ 0) in advanced.
    exact (ih _ _ advanced).
Qed.

(** Start the dependent application comparison with empty substitutions. *)
Lemma cumul_app_spine_comparison Γ s s' T T' Δ Δ' args args' f f' :
  app_spine_comparison Γ s s' T T' (List.rev Δ) (List.rev Δ') [] [] args args' ->
  compared Γ f f' (it_mkProd_or_LetIn Δ s T) ->
  ∑ τ, spine_substitution (List.rev Δ) args [] = Some τ ×
    compared Γ (mkApps f (app_spine Δ s T args))
      (mkApps f' (app_spine Δ' s' T' args')) (subst0 τ T).
Proof.
  intros walk heads.
  apply (cumul_app_spine_tel_comparison _ _ _ _ _ _ _ _ _ _ _ _ _ walk).
  now rw List.rev_involutive subst_empty.
Qed.
End PairedSpine.

Section RelatedTelescopes.
Context {cf : checker_flags} (scheme : PElimEliminators.induction_hypothesis_scheme) (Σ : global_env_ext).
Local Abbreviation typed := (typing scheme Σ).
Local Abbreviation conv := (convSpec scheme
  (typing scheme) Σ).
Local Abbreviation formed := (All_local_env (lift_typing1 typed)).

(** The declarations are compared in the context of their preceding left
    binders. Each side retains its own annotations for building the products. *)
Inductive telescope_comparison (Γ : context) : context -> context -> Type :=
| telescope_comparison_nil : telescope_comparison Γ [] []
| telescope_comparison_ass Δ Δ' na na' s s' A A' :
    telescope_comparison Γ Δ Δ' ->
    eq_binder_annot na na' ->
    compare_sort Σ Conv s s' ->
    wf_sort Σ s ->
    wf_sort Σ s' ->
    lift_typing1 typed (Γ ,,, Δ) (j_vass_s na A s) ->
    conv (Γ ,,, Δ) A A' (tSort s) ->
    telescope_comparison Γ (vass na s A :: Δ) (vass na' s' A' :: Δ')
| telescope_comparison_def Δ Δ' na na' s s' A A' value value' :
    telescope_comparison Γ Δ Δ' ->
    eq_binder_annot na na' ->
    compare_sort Σ Conv s s' ->
    wf_sort Σ s ->
    wf_sort Σ s' ->
    lift_typing1 typed (Γ ,,, Δ)
      (Judge (Some value) A (Some s) (Some na.(binder_relevance))) ->
    conv (Γ ,,, Δ) A A' (tSort s) ->
    conv (Γ ,,, Δ) value value' A ->
    telescope_comparison Γ (vdef na s value A :: Δ) (vdef na' s' value' A' :: Δ').

Lemma telescope_comparison_length Γ Δ Δ' :
  telescope_comparison Γ Δ Δ' -> #|Δ| = #|Δ'|.
Proof. induction 1; cbn; congruence. Qed.

(** Products preserve comparison of their explicit binders and result type. *)
Lemma cumul_telescope_products Γ Δ Δ' T T' s s' :
  telescope_comparison Γ Δ Δ' ->
  wf_sort Σ s ->
  wf_sort Σ s' ->
  compare_sort Σ Conv s s' ->
  conv (Γ ,,, Δ) T T' (tSort s) ->
  conv Γ (it_mkProd_or_LetIn Δ s T) (it_mkProd_or_LetIn Δ' s' T')
    (tSort (it_sort_of_prod Δ s)).
Proof.
  intros telescopes.
  induction telescopes as [|Δ Δ' na na' sd sd' A A' rest ih names sorts
    domain_sort domain_sort' binder domains|Δ Δ' na na' sd sd' A A' value value'
    rest ih names sorts domain_sort domain_sort' binder domains values] in T, T', s, s' |- *.
  - intros _ _ _ bodies. exact bodies.
  - intros result_sort result_sort' result_sorts bodies.
    cbn [it_mkProd_or_LetIn fold_left it_sort_of_prod].
    apply ih.
    + now apply wf_sort_product.
    + now apply wf_sort_product.
    + now apply compare_sort_product.
    + eapply conv_Prod; eassumption.
  - intros result_sort result_sort' result_sorts bodies.
    cbn [it_mkProd_or_LetIn fold_left it_sort_of_prod].
    apply ih; [exact result_sort|exact result_sort'|exact result_sorts|].
    pose proof (cumulSpec0_wf_local _ _ _ _ _ _ bodies) as local_left.
    change (conv (Γ ,,, Δ) (tLetIn na sd value A T (tSort s))
      (tLetIn na' sd' value' A' T' (tSort s')) (subst0 [value] (tSort s))).
    eapply conv_LetIn; try eassumption.
    apply conv_Sort; assumption.
Qed.

Section SubstituteTelescope.
Context (subst_typing : forall Γ t T, typed Γ t T ->
  typing_subst_pred scheme Σ Γ t T).
Context (subst_comparison : forall Γ t u T, conv Γ t u T ->
  comparison_subst_pred scheme Σ Γ t u T).

(** Substitute one checked argument into both compared telescopes. *)
Lemma telescope_comparison_subst Γ binder value Δ Δ' :
  typed Γ value binder.(decl_type) ->
  (forall body, binder.(decl_body) = Some body -> value = body) ->
  telescope_comparison (binder :: Γ) Δ Δ' ->
  telescope_comparison Γ (subst_context [value] 0 Δ) (subst_context [value] 0 Δ').
Proof.
  intros value_checked local_value related.
  induction related as [|Δ Δ' na na' sd sd' A A' rest ih names sorts
    domain_sort domain_sort' binder_checked domains|Δ Δ' na na' sd sd' A A' body body'
    rest ih names sorts domain_sort domain_sort' binder_checked domains values].
  - constructor.
  - pose proof (cumulSpec0_wf_local _ _ _ _ _ _ domains) as local_source.
    pose proof (wf_local_subst_singleton _ _ subst_typing Γ Δ binder value
      value_checked local_value local_source) as local_target.
    pose proof (subst_comparison _ _ _ _ domains Γ Δ binder value eq_refl
      value_checked local_value local_target) as domain_comparison.
    pose proof (subst_typing_binder _ _ Γ Δ binder value
      (j_vass_s na A sd) value_checked local_value local_target) as binder_subst.
    rw !subst_context_snoc !Nat.add_0_r -(telescope_comparison_length _ _ _ rest).
    unfold subst_decl, map_decl. cbn.
    constructor; try eassumption.
    apply binder_subst. eapply lift_typing_impl; [exact binder_checked|].
    intros t T checked. exact (subst_typing _ _ _ checked).
  - pose proof (cumulSpec0_wf_local _ _ _ _ _ _ domains) as local_source.
    pose proof (wf_local_subst_singleton _ _ subst_typing Γ Δ binder value
      value_checked local_value local_source) as local_target.
    pose proof (subst_comparison _ _ _ _ domains Γ Δ binder value eq_refl
      value_checked local_value local_target) as domain_comparison.
    pose proof (subst_comparison _ _ _ _ values Γ Δ binder value eq_refl
      value_checked local_value local_target) as value_comparison.
    pose proof (subst_typing_binder _ _ Γ Δ binder value
      (Judge (Some body) A (Some sd) (Some na.(binder_relevance)))
      value_checked local_value local_target) as binder_subst.
    rw !subst_context_snoc !Nat.add_0_r -(telescope_comparison_length _ _ _ rest).
    unfold subst_decl, map_decl. cbn.
    constructor; try eassumption.
    apply binder_subst. eapply lift_typing_impl; [exact binder_checked|].
    intros t T checked. exact (subst_typing _ _ _ checked).
Qed.
End SubstituteTelescope.
End RelatedTelescopes.

Section OldestDeclaration.
Context {cf : checker_flags} (scheme : PElimEliminators.induction_hypothesis_scheme) (Σ : global_env_ext).
Local Abbreviation related := (telescope_comparison scheme Σ).

Lemma telescope_comparison_oldest Γ Δ Δ' d d' :
  related Γ (Δ ++ [d]) (Δ' ++ [d']) ->
  related Γ [d] [d'] × related (Γ ,, d) Δ Δ'.
Proof.
  intros compared_tel.
  assert (sizes : #|Δ| = #|Δ'|).
  { pose proof (telescope_comparison_length _ _ _ _ _ compared_tel) as lengths.
    rw !length_app /= !Nat.add_1_r in lengths. now apply Nat.succ_inj. }
  induction Δ as [|decl Δ ih] in Δ', compared_tel, sizes |- *;
    destruct Δ' as [|decl' Δ']; cbn [length app] in *; try discriminate.
  - split; [exact compared_tel|constructor].
  - assert (tails_len : #|Δ| = #|Δ'|) by congruence.
    destruct decl as [na [value|] A sd], decl' as [na' [value'|] A' sd'].
    all: depelim compared_tel.
    all: match goal with
      | tail : related _ (_ ++ [_]) (_ ++ [_]) |- _ =>
        destruct (ih _ tail tails_len) as [oldest rest]
      end.
    all: split; [exact oldest|].
    all: constructor; try assumption.
    all: unfold app_context, snoc in *;
    match goal with |- context [_ ++ ?first :: ?outer] =>
      replace (first :: outer) with ([first] ++ outer) by reflexivity; now rw app_assoc
    end.
Qed.

Lemma telescope_comparison_product_sorts Γ Δ Δ' s s' :
  related Γ Δ Δ' -> wf_sort Σ s -> wf_sort Σ s' -> compare_sort Σ Conv s s' ->
  wf_sort Σ (it_sort_of_prod Δ s) ×
  wf_sort Σ (it_sort_of_prod Δ' s') ×
  compare_sort Σ Conv (it_sort_of_prod Δ s) (it_sort_of_prod Δ' s').
Proof.
  induction 1 in s, s' |- *; cbn [it_sort_of_prod fold_left];
    intros left_valid right_valid results.
  - exact (left_valid, (right_valid, results)).
  - apply IHX; [now apply wf_sort_product|now apply wf_sort_product|now apply compare_sort_product].
  - now apply IHX.
Qed.
End OldestDeclaration.

Local Lemma subst_context_oldest σ k Δ d :
  subst_context σ k (Δ ++ [d]) =
  subst_context σ (S k) Δ ++ [subst_decl σ k d].
Proof.
  induction Δ as [|head Δ ih].
  - cbn [app]. now rw (subst_context_snoc _ _ []) Nat.add_0_l.
  - cbn [app]. rw !subst_context_snoc ih length_app /=.
    replace (#|Δ| + 1 + k) with (#|Δ| + S k) by lia. reflexivity.
Qed.

Section FromRelatedTelescope.
Context {cf : checker_flags} (scheme : PElimEliminators.induction_hypothesis_scheme) (Σ : global_env_ext).
Local Abbreviation typed := (typing scheme Σ).
Local Abbreviation conv := (convSpec scheme (typing scheme) Σ).
Local Abbreviation related := (telescope_comparison scheme Σ).

(** The application consumes the oldest entries. A witness carries the
    related instantiated telescopes and compared results at each assumption.
    At lets, only sorting on the left is needed for zeta. *)
Fixpoint telescope_spine_prefixes (Γ : context) (s s' : sort) (T T' : term)
    (tel tel' : context) (σ σ' args args' : list term) {struct tel} : Type :=
  match tel, tel' with
  | [], [] => match args, args' with [], [] => unit | _, _ => Empty_set end
  | d :: tail, d' :: tail' =>
    match d.(decl_body), d'.(decl_body) with
    | None, None =>
      match args, args' with
      | a :: rest, a' :: rest' =>
        related Γ (subst_context σ 0 (List.rev tel)) (subst_context σ' 0 (List.rev tel')) ×
        conv (Γ ,,, subst_context σ 0 (List.rev tel))
          (subst σ #|tel| T) (subst σ' #|tel'| T') (tSort s) ×
        conv Γ a a' (subst0 σ d.(decl_type)) ×
        telescope_spine_prefixes Γ s s' T T' tail tail' (a :: σ) (a' :: σ') rest rest'
      | _, _ => Empty_set
      end
    | Some b, Some b' =>
      typed Γ (subst0 σ (it_mkProd_or_LetIn (List.rev tel) s T)) (tSort (it_sort_of_prod (List.rev tel) s)) ×
      wf_sort Σ (it_sort_of_prod (List.rev tail) s) ×
      telescope_spine_prefixes Γ s s' T T' tail tail' (subst0 σ b :: σ) (subst0 σ' b' :: σ') args args'
    | _, _ => Empty_set
    end
  | _, _ => Empty_set
  end.

(** The related telescopes give the exact annotations used at each
    application, including the codomain under the left binder. *)
Lemma app_spine_comparison_of_prefixes Γ s s' T T' tel tel' σ σ' args args' :
  wf_sort Σ s -> wf_sort Σ s' -> compare_sort Σ Conv s s' ->
  telescope_spine_prefixes Γ s s' T T' tel tel' σ σ' args args' ->
  app_spine_comparison scheme Σ Γ s s' T T' tel tel' σ σ' args args'.
Proof.
  intros result_sort result_sort' result_sorts.
  induction tel as [|[na [b|] A sd] tel ih] in tel', σ, σ', args, args' |- *;
    destruct tel' as [|[na' [b'|] A' sd'] tel']; try solve [intros []].
  - destruct args, args'; intros; try contradiction. constructor.
  - cbn [telescope_spine_prefixes decl_body]. intros [left_type [left_residual walk]].
    cbn [List.rev] in left_type. rw it_mkProd_or_LetIn_app /= in left_type.
    destruct (annotated_let_body _ _ _ _ _ _ _ _ _ left_type) as [left_binder codomain].
    apply app_spine_comparison_def; try assumption.
    now apply ih.
  - destruct args as [|a args], args' as [|a' args']; try solve [intros []].
    cbn [telescope_spine_prefixes decl_type decl_body List.rev length].
    intros [contexts [bodies [values suffix]]].
    rw !subst_context_oldest in contexts.
    change (related Γ (subst_context σ 1 (List.rev tel) ++ [vass na sd (subst0 σ A)])
      (subst_context σ' 1 (List.rev tel') ++ [vass na' sd' (subst0 σ' A')])) in contexts.
    destruct (telescope_comparison_oldest _ _ _ _ _ _ _ contexts) as [oldest rest].
    pose proof (telescope_comparison_product_sorts _ _ _ _ _ _ _ rest
      result_sort result_sort' result_sorts) as sorted.
    rw !subst_it_sort_of_prod in sorted.
    destruct sorted as [sort_left [sort_right sort_relation]].
    assert (codomains : conv (Γ ,, vass na sd (subst0 σ A))
        (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T))
        (subst σ' 1 (it_mkProd_or_LetIn (List.rev tel') s' T'))
        (tSort (it_sort_of_prod (List.rev tel) s))).
    { rw !subst_it_mkProd_or_LetIn.
      rw -(subst_it_sort_of_prod σ 1 (List.rev tel) s).
      eapply cumul_telescope_products; [exact rest|exact result_sort|exact result_sort'|exact result_sorts|].
      rw subst_context_oldest in bodies.
      unfold app_context, snoc in *.
      rw -app_assoc in bodies.
      change (conv (subst_context σ 1 (List.rev tel) ++ vass na sd (subst0 σ A) :: Γ)
        (subst σ (S #|tel|) T) (subst σ' (S #|tel'|) T') (tSort s)) in bodies.
      now rw !List.length_rev !Nat.add_1_r.
    }
    depelim oldest.
    apply app_spine_comparison_ass; try eassumption.
    now apply ih.
Qed.
End FromRelatedTelescope.

Section TelescopeReflexivity.
Context {cf : checker_flags} (scheme : PElimEliminators.induction_hypothesis_scheme) (Σ : global_env_ext).
Local Abbreviation typed := (typing scheme Σ).

Lemma telescope_comparison_refl Γ Δ :
  All_local_env (lift_typing1 typed) (Γ ,,, Δ) ->
  All (fun d : context_decl => wf_sort Σ d.(decl_sort)) Δ ->
  telescope_comparison scheme Σ Γ Δ Δ.
Proof.
  intros formed sorts.
  induction sorts as [|[na [body|] A s] Δ sort_valid rest ih]; [constructor| |].
  - destruct (All_local_env_tip formed) as [tail binder].
    apply telescope_comparison_def; try assumption; try reflexivity.
    + now apply ih.
    + apply conv_Refl. exact (unlift_TypUniv binder).
    + apply conv_Refl. exact (unlift_TermTyp binder).
  - destruct (All_local_env_tip formed) as [tail binder].
    apply telescope_comparison_ass; try assumption; try reflexivity.
    + now apply ih.
    + apply conv_Refl. exact (unlift_TypUniv binder).
Qed.
End TelescopeReflexivity.

Section ContextWeakening.
Context {cf : checker_flags} (scheme : PElimEliminators.induction_hypothesis_scheme) (Σ : global_env_ext).
Local Abbreviation typed := (typing scheme Σ).
Local Abbreviation compared := (convSpec0 scheme
  (typing scheme) Σ).
Local Abbreviation local := (All_local_env (lift_typing1 typed)).
Local Abbreviation related := (telescope_comparison scheme Σ).
Context (insert : forall Γ t T, typed Γ t T ->
  typing_insert_pred scheme (Σ := Σ) Γ t T).
Context (insert_comparison : forall Γ t u T, compared Γ t u T ->
  comparison_insert_pred scheme (Σ := Σ) Γ t u T).

(** Insert a formed context before both compared telescopes. *)
Lemma telescope_comparison_weaken Γ Δ Δ' added :
  related Γ Δ Δ' -> local (added ++ Γ) ->
  related (added ++ Γ) (lift_context #|added| 0 Δ) (lift_context #|added| 0 Δ').
Proof.
  intros telescopes formed.
  induction telescopes as [|Δ Δ' na na' sd sd' A A' rest ih names sorts
    domain_sort domain_sort' binder domains|Δ Δ' na na' sd sd' A A' body body'
    rest ih names sorts domain_sort domain_sort' binder domains values].
  - constructor.
  - pose proof (comparison_insert_context _ _ insert insert_comparison Γ Δ added
      _ _ _ domains formed) as compared_domains.
    pose proof (cumulSpec0_wf_local _ _ _ _ _ _ domains) as under.
    pose proof (wf_local_insert_context _ _ insert Γ Δ added under formed) as under'.
    rw !lift_context_cons !Nat.add_0_r -(telescope_comparison_length _ _ _ _ _ rest).
    unfold lift_decl, map_decl. cbn. constructor; try eassumption.
    destruct binder as [value_checked [q [domain_checked flags]]].
    split; [exact tt|].
    exists q. split; [|exact flags].
    exact (typing_insert_context _ _ insert Γ Δ added _ _ domain_checked formed).
  - pose proof (comparison_insert_context _ _ insert insert_comparison Γ Δ added
      _ _ _ domains formed) as compared_domains.
    pose proof (comparison_insert_context _ _ insert insert_comparison Γ Δ added
      _ _ _ values formed) as compared_values.
    pose proof (cumulSpec0_wf_local _ _ _ _ _ _ domains) as under.
    pose proof (wf_local_insert_context _ _ insert Γ Δ added under formed) as under'.
    rw !lift_context_cons !Nat.add_0_r -(telescope_comparison_length _ _ _ _ _ rest).
    unfold lift_decl, map_decl. cbn. constructor; try eassumption.
    destruct binder as [value_checked [q [domain_checked flags]]].
    split; [apply (typing_insert_context _ _ insert Γ Δ added _ _ value_checked formed)|].
    exists q. split; [|exact flags].
    exact (typing_insert_context _ _ insert Γ Δ added _ _ domain_checked formed).
Qed.
End ContextWeakening.

Section RelatedContextTransport.
Context {cf : checker_flags}.
Context (scheme : PElimEliminators.induction_hypothesis_scheme) (Σ : global_env_ext).
Local Abbreviation typed := (typing scheme Σ).
Local Abbreviation compared := (convSpec0 scheme
  (typing scheme) Σ).
Local Abbreviation local := (All_local_env (lift_typing1 typed)).

Context (type_insert : forall Γ t T, typed Γ t T ->
  typing_insert_pred scheme (Σ := Σ) Γ t T).
Context (compare_insert : forall Γ t u T, compared Γ t u T ->
  comparison_insert_pred scheme (Σ := Σ) Γ t u T).
Context (no_constructor : forall pair mib idecl cdecl,
  declared_constructor Σ pair mib idecl cdecl -> False).

(** A context transport extends to a shared suffix of newer declarations.
    A fixed suffix accounts for judgments under a binder whose domain is
    itself defined in the related part of the context. *)
Definition telescope_context_transport (source target : context) : Type :=
  (forall Δ, local (Δ ++ source) -> local (Δ ++ target)) ×
  ((forall Δ t T, typed (Δ ++ source) t T -> typed (Δ ++ target) t T) ×
   (forall Δ t u T, compared (Δ ++ source) t u T ->
     compared (Δ ++ target) t u T)).

Local Lemma telescope_context_transport_from_relation
    (relation : context -> context -> Type) source target :
  (forall Γ Γ' decl, relation Γ Γ' -> relation (Γ ,, decl) (Γ' ,, decl)) ->
  (forall Γ Γ' t T, typed Γ t T -> relation Γ Γ' -> local Γ' -> typed Γ' t T) ->
  (forall Γ Γ' t u T, compared Γ t u T ->
    relation Γ Γ' -> local Γ' -> compared Γ' t u T) ->
  relation source target -> local target ->
  telescope_context_transport source target.
Proof.
  intros extend typing_transport comparison_transport related formed.
  assert (related_under : forall Δ, relation (Δ ++ source) (Δ ++ target)).
  { intro Δ. induction Δ; [exact related|now apply extend]. }
  assert (formed_under : forall Δ, local (Δ ++ source) -> local (Δ ++ target)).
  { intro Δ. induction Δ as [|d Δ ih]; [exact (fun _ => formed)|].
    intro source_formed. cbn [app] in *.
    destruct (All_local_env_tip source_formed) as [tail head].
    specialize (ih tail).
    apply All_local_env_snoc; [exact ih|].
    eapply lift_typing_impl; [exact head|].
    intros t T checked. exact (typing_transport _ _ _ _ checked (related_under Δ) ih). }
  split; [exact formed_under|]. split.
  - intros Δ t T checked. apply (typing_transport _ _ _ _ checked (related_under Δ)).
    apply formed_under. exact (typing_wf_local _ _ _ _ _ checked).
  - intros Δ t u T compared. apply (comparison_transport _ _ _ _ _ compared (related_under Δ)).
    apply formed_under. exact (cumulSpec0_wf_local _ _ _ _ _ _ compared).
Qed.

Local Lemma telescope_context_transport_compose Γ Γ' Γ'' :
  telescope_context_transport Γ Γ' ->
  telescope_context_transport Γ' Γ'' ->
  telescope_context_transport Γ Γ''.
Proof.
  intros [formed [terms comparisons]] [formed' [terms' comparisons']]. split; [|split].
  - intros Δ evidence. exact (formed' Δ (formed Δ evidence)).
  - intros Δ t T evidence. exact (terms' Δ t T (terms Δ t T evidence)).
  - intros Δ t u T evidence. exact (comparisons' Δ t u T (comparisons Δ t u T evidence)).
Qed.

Local Lemma telescope_context_transport_extend Γ Γ' d :
  telescope_context_transport Γ Γ' ->
  telescope_context_transport (Γ ,, d) (Γ' ,, d).
Proof.
  intros [formed [terms comparisons]]. split; [|split].
  - intros Δ evidence. specialize (formed (Δ ++ [d])). now rw -!app_assoc in formed.
  - intros Δ t T evidence. specialize (terms (Δ ++ [d]) t T). now rw -!app_assoc in terms.
  - intros Δ t u T evidence. specialize (comparisons (Δ ++ [d]) t u T).
    now rw -!app_assoc in comparisons.
Qed.

(** Read judgments under the right telescope in the formed left context
    where the declaration comparisons are stated. *)
Lemma telescope_comparison_transport_right_to_left Γ Δ Δ' :
  telescope_comparison scheme Σ Γ Δ Δ' ->
  local (Γ ,,, Δ) -> local (Γ ,,, Δ') ->
  telescope_context_transport (Γ ,,, Δ') (Γ ,,, Δ).
Proof.
  intro telescopes.
  induction telescopes as [|Δ Δ' na na' sd sd' A A' rest ih names sorts
    domain_sort domain_sort' binder domains|Δ Δ' na na' sd sd' A A' value value'
    rest ih names sorts domain_sort domain_sort' binder domains values].
  - intros _ _. split; [|split]; trivial.
  - intros formed formed'. cbn [app_context] in *.
    pose proof (All_local_env_tip formed).1 as local_left.
    destruct (All_local_env_tip formed') as [local_right binder_right].
    specialize (ih local_left local_right).
    eapply telescope_context_transport_compose;
      [apply telescope_context_transport_extend; exact ih|].
    assert (source_domain : typed (Γ ,,, Δ) A' (tSort sd')).
    { exact (ih.2.1 [] _ _ (unlift_TypUniv binder_right)). }
    assert (domains' : compared (Γ ,,, Δ) A A' (tSort sd')).
    { exact (comparison_at_comparable_sort _ _ _ _ _ _ _ domain_sort domain_sort' sorts domains). }
    eapply telescope_context_transport_from_relation with
      (relation := assumption_context_change scheme Σ).
    + intros. now constructor.
    + intros lower upper t T checked related wellformed.
      exact ((assumption_context_change_typing_comparison _ _ type_insert compare_insert
        no_constructor).1 _ _ _ checked _ related wellformed).
    + intros lower upper t u T checked related wellformed.
      exact ((assumption_context_change_typing_comparison _ _ type_insert compare_insert
        no_constructor).2 _ _ _ _ checked _ related wellformed).
    + now constructor.
    + exact formed.
  - intros formed formed'. cbn [app_context] in *.
    pose proof (All_local_env_tip formed).1 as local_left.
    destruct (All_local_env_tip formed') as [local_right binder_right].
    specialize (ih local_left local_right).
    eapply telescope_context_transport_compose;
      [apply telescope_context_transport_extend; exact ih|].
    assert (source_domain : typed (Γ ,,, Δ) A' (tSort sd')).
    { exact (ih.2.1 [] _ _ (unlift_TypUniv binder_right)). }
    assert (domains' : compared (Γ ,,, Δ) A A' (tSort sd')).
    { exact (comparison_at_comparable_sort _ _ _ _ _ _ _ domain_sort domain_sort' sorts domains). }
    eapply telescope_context_transport_from_relation with
      (relation := definition_declaration_change scheme Σ).
    + intros. now constructor.
    + intros lower upper t T checked related wellformed.
      exact ((definition_declaration_change_typing_comparison _ _ type_insert compare_insert
        no_constructor).1 _ _ _ checked _ related wellformed).
    + intros lower upper t u T checked related wellformed.
      exact ((definition_declaration_change_typing_comparison _ _ type_insert compare_insert
        no_constructor).2 _ _ _ _ checked _ related wellformed).
    + eapply definition_declaration_change_here with (s := sd'); eassumption.
    + exact formed.
Qed.
End RelatedContextTransport.

Section FullVariableInstantiation.
Context {cf : checker_flags}.
Context (scheme : PElimEliminators.induction_hypothesis_scheme) (Σ : global_env_ext).
Local Abbreviation typed := (PElimTyping.typing scheme Σ).
Local Abbreviation compared := (convSpec0 scheme
  (PElimTyping.typing scheme) Σ).
Local Abbreviation local := (All_local_env (lift_typing1 typed)).
Local Abbreviation valid_sorts := (All (fun d : context_decl => wf_sort Σ d.(decl_sort))).

Context (insert : forall Γ t T, typed Γ t T ->
  typing_insert_pred scheme (Σ := Σ) Γ t T).
Context (compare_insert : forall Γ t u T, compared Γ t u T ->
  comparison_insert_pred scheme (Σ := Σ) Γ t u T).
Context (substitute : forall Γ t T, typed Γ t T ->
  typing_subst_pred scheme Σ Γ t T).
Context (no_constructor : forall pair mib idecl cdecl,
  declared_constructor Σ pair mib idecl cdecl -> False).

(** Compare the residual telescopes of two convertible activations of the
    oldest definition, including every later stored definition body. *)
Lemma telescope_comparison_subst_definition Γ Δ na sd A value replacement :
  wf_sort Σ sd ->
  valid_sorts Δ ->
  typed Γ replacement A ->
  compared Γ value replacement A ->
  local (Δ ++ vdef na sd value A :: Γ) ->
  telescope_comparison scheme Σ Γ
    (subst_context [value] 0 Δ) (subst_context [replacement] 0 Δ).
Proof.
  intros oldest_sort all_sorts replacement_typed values formed.
  induction all_sorts as [|[name body B s] Δ sort_ok sorts ih]; [constructor|].
  destruct (All_local_env_tip formed) as [tail binder].
  specialize (ih tail).
  assert (sort_valid : wf_sort Σ s) by exact sort_ok.
  pose proof (unlift_TypUniv binder) as domain_typed.
  assert (sort_typed : typed (Δ ++ vdef na sd value A :: Γ) (tSort s) (tSort (Sort.super s)))
    by now apply type_Sort.
  pose proof (compared_subst_definition_under_telescope scheme
    Σ insert compare_insert substitute no_constructor Γ Δ na sd A value replacement
    B (tSort s) (Sort.super s) oldest_sort (wf_sort_super s sort_valid) sorts
    replacement_typed values sort_typed domain_typed) as domains.
  pose proof (All_local_env_app_inv formed).1 as oldest_formed.
  pose proof (All_local_env_tip oldest_formed).2.1 as stored_typed.
  assert (substituted_formed : local (subst_context [value] 0 (mkdecl name body B s :: Δ) ++ Γ)).
  { eapply wf_local_subst_singleton with (binder := vdef na sd value A);
      [exact substitute|exact stored_typed| |exact formed].
    intros stored same. now injection same. }
  rw !subst_context_snoc !Nat.add_0_r in substituted_formed |- *.
  pose proof (All_local_env_tip substituted_formed).2 as binder_typed.
  destruct body as [term|].
  - eapply telescope_comparison_def; try eassumption; try reflexivity; try apply eq_sort_refl.
    apply (compared_subst_definition_under_telescope scheme
    Σ insert compare_insert substitute no_constructor Γ Δ na sd A value replacement
      term B s); try assumption.
    exact (unlift_TermTyp binder).
  - eapply telescope_comparison_ass; try eassumption; try reflexivity; try apply eq_sort_refl.
Qed.

End FullVariableInstantiation.

Section TelescopeTransitivity.
Context {cf : checker_flags}.
Context (scheme : PElimEliminators.induction_hypothesis_scheme) (Σ : global_env_ext).
Local Abbreviation typed := (typing scheme Σ).
Local Abbreviation compared := (convSpec0 scheme
  (typing scheme) Σ).
Local Abbreviation local := (All_local_env (lift_typing1 typed)).
Local Abbreviation related :=
  (telescope_comparison scheme Σ).

Context (type_insert : forall Γ t T, typed Γ t T ->
  typing_insert_pred scheme (Σ := Σ) Γ t T).
Context (compare_insert : forall Γ t u T, compared Γ t u T ->
  comparison_insert_pred scheme (Σ := Σ) Γ t u T).
Context (no_constructor : forall pair mib idecl cdecl,
  declared_constructor Σ pair mib idecl cdecl -> False).

(** Compose telescope comparisons by transporting the second comparison
    into the local context of the first. Each binder's domain is sorted
    by the corresponding comparison, supplying the required local formation. *)
Lemma telescope_comparison_trans Γ left middle right :
  related Γ left middle -> related Γ middle right -> related Γ left right.
Proof.
  intro first.
  induction first as
    [|left middle na nm sl sm A M rest ih names sorts wl wm binder domains
     |left middle na nm sl sm A M value valueM rest ih names sorts wl wm binder domains values]
    in right |- *; intro second; depelim second.
  - constructor.
  - pose proof (typing_wf_local _ _ _ _ _ (unlift_TypUniv binder)) as left_formed.
    pose proof (typing_wf_local _ _ _ _ _ (unlift_TypUniv l)) as middle_formed.
    pose proof (telescope_comparison_transport_right_to_left _ _ type_insert compare_insert
      no_constructor Γ left middle rest left_formed middle_formed).2.2 as transport.
    apply telescope_comparison_ass; try assumption.
    + now apply ih.
    + unfold eq_binder_annot in *. now transitivity nm.(binder_relevance).
    + now transitivity sm.
    + eapply conv_Trans; [exact left_formed|exact domains|].
      eapply comparison_at_comparable_sort; [exact wm|exact wl|now symmetry|].
      exact (transport [] _ _ _ c0).
  - pose proof (typing_wf_local _ _ _ _ _ (unlift_TypUniv binder)) as left_formed.
    pose proof (typing_wf_local _ _ _ _ _ (unlift_TypUniv l)) as middle_formed.
    pose proof (telescope_comparison_transport_right_to_left _ _ type_insert compare_insert
      no_constructor Γ left middle rest left_formed middle_formed).2.2 as transport.
    apply telescope_comparison_def; try assumption.
    + now apply ih.
    + unfold eq_binder_annot in *. now transitivity nm.(binder_relevance).
    + now transitivity sm.
    + eapply conv_Trans; [exact left_formed|exact domains|].
      eapply comparison_at_comparable_sort; [exact wm|exact wl|now symmetry|].
      exact (transport [] _ _ _ c0).
    + eapply conv_Trans; [exact left_formed|exact values|].
      eapply conv_Conv with (s := sl).
      * exact (transport [] _ _ _ c1).
      * exact (unlift_TypUniv binder).
      * now apply conv_Sym.
Qed.
End TelescopeTransitivity.

Section TerminalComparison.
Context {cf : checker_flags} (scheme : PElimEliminators.induction_hypothesis_scheme) (Σ : global_env_ext).
Local Abbreviation typed := (typing scheme Σ).
Local Abbreviation compared := (convSpec0 scheme (typing scheme) Σ).
Local Abbreviation local := (All_local_env (lift_typing1 typed)).
Local Abbreviation related := (telescope_comparison scheme Σ).

Context (insert : forall Γ t T, typed Γ t T ->
  typing_insert_pred scheme (Σ := Σ) Γ t T).
Context (compare_insert : forall Γ t u T, compared Γ t u T ->
  comparison_insert_pred scheme (Σ := Σ) Γ t u T).
Context (substitute : forall Γ t T, typed Γ t T ->
  typing_subst_pred scheme Σ Γ t T).
Context (compare_subst : forall Γ t u T, compared Γ t u T ->
  comparison_subst_pred scheme Σ Γ t u T).
Context (no_constructor : forall pair mib idecl cdecl,
  declared_constructor Σ pair mib idecl cdecl -> False).

Local Lemma telescope_comparison_left_sorts Γ Δ Δ' :
  related Γ Δ Δ' -> All (fun decl : context_decl => wf_sort Σ decl.(decl_sort)) Δ.
Proof. intro compared_contexts. induction compared_contexts; now constructor. Qed.

Local Lemma telescope_comparison_right_sorts Γ Δ Δ' :
  related Γ Δ Δ' -> All (fun decl : context_decl => wf_sort Σ decl.(decl_sort)) Δ'.
Proof. intro compared_contexts. induction compared_contexts; now constructor. Qed.

Local Lemma telescope_comparison_singleton_domain Γ d d' :
  related Γ [d] [d'] ->
  wf_sort Σ d.(decl_sort) × typed Γ d.(decl_type) (tSort d.(decl_sort)) ×
    compared Γ d.(decl_type) d'.(decl_type) (tSort d.(decl_sort)).
Proof.
  intro compared_contexts. depelim compared_contexts.
  all: split; [assumption|split; [exact (unlift_TypUniv l)|assumption]].
Qed.

Local Lemma typed_replace_head_by_value Γ Δ d value t T :
  typed Γ value d.(decl_type) ->
  (forall body, d.(decl_body) = Some body -> value = body) ->
  typed (Δ ++ d :: Γ) t T ->
  typed (Δ ++ vdef d.(decl_name) d.(decl_sort) value d.(decl_type) :: Γ) t T.
Proof.
  destruct d as [na [stored|] A sd]; cbn.
  - intros checked stored_value typed_term. now rw (stored_value _ eq_refl).
  - intros checked _ typed_term.
    exact (assumption_to_definition_typing scheme Σ insert compare_insert no_constructor
      Γ Δ na sd A value t T checked typed_term).
Qed.

(** Instantiate an existing result comparison with the left value, then
    change the right endpoint to the right value at the same left result
    sort. The right endpoint is checked under its own declarations before
    being transported to the left context. *)
Lemma compare_terminal_after_binder Γ d d' Δ Δ' left_value right_value T T' s s' :
  wf_sort Σ s -> wf_sort Σ s' -> compare_sort Σ Conv s s' ->
  related Γ [d] [d'] -> related (d :: Γ) Δ Δ' ->
  typed (Δ ++ d :: Γ) T (tSort s) ->
  typed (Δ' ++ d' :: Γ) T' (tSort s') ->
  compared (Δ ++ d :: Γ) T T' (tSort s) ->
  typed Γ left_value d.(decl_type) ->
  typed Γ right_value d'.(decl_type) ->
  compared Γ left_value right_value d.(decl_type) ->
  (forall body, d.(decl_body) = Some body -> left_value = body) ->
  compared (subst_context [left_value] 0 Δ ++ Γ)
    (subst [left_value] #|Δ| T) (subst [right_value] #|Δ'| T') (tSort s).
Proof.
  intros wf_s wf_s' result_sorts head tail left_checked right_checked endpoints
    left_value_checked right_value_checked values stores.
  pose proof (typing_wf_local _ _ _ _ _ left_checked) as left_formed.
  pose proof (typing_wf_local _ _ _ _ _ right_checked) as right_formed.
  pose proof (All_local_env_app_inv left_formed).1 as left_lower.
  pose proof (All_local_env_app_inv right_formed).1 as right_lower.
  pose proof (telescope_comparison_transport_right_to_left scheme Σ insert compare_insert no_constructor
    Γ [d] [d'] head left_lower right_lower).2.1 as head_transport.
  pose proof (head_transport Δ' _ _ right_checked) as right_checked_at_head.
  pose proof (typing_wf_local _ _ _ _ _ right_checked_at_head) as right_formed_at_head.
  pose proof (telescope_comparison_transport_right_to_left scheme Σ insert compare_insert no_constructor
    (d :: Γ) Δ Δ' tail left_formed right_formed_at_head).2.1 as tail_transport.
  pose proof (tail_transport [] _ _ right_checked_at_head) as right_checked_at_left.
  pose proof (typing_at_comparable_sort scheme Σ _ _ _ _ wf_s' wf_s
    ltac:(now symmetry) right_checked_at_left) as right_at_left_sort.
  destruct (telescope_comparison_singleton_domain _ _ _ head)
    as [domain_valid [domain_sorted domains]].
  assert (right_at_left_domain : typed Γ right_value d.(decl_type)).
  { eapply type_Conv; [exact right_value_checked|exact domain_sorted|now apply conv_Sym]. }
  pose proof (wf_local_subst_singleton scheme Σ substitute Γ Δ d left_value
    left_value_checked stores left_formed) as specialized_formed.
  pose proof (compare_subst _ _ _ _ endpoints Γ Δ d left_value eq_refl
    left_value_checked stores specialized_formed) as instantiated_endpoints.
  pose proof (typed_replace_head_by_value Γ Δ d left_value _ _ left_value_checked
    stores right_at_left_sort) as same_definition.
  assert (sort_under_definition :
    typed (Δ ++ vdef d.(decl_name) d.(decl_sort) left_value d.(decl_type) :: Γ)
      (tSort s) (tSort (Sort.super s))).
  { apply type_Sort; [exact (typing_wf_local _ _ _ _ _ same_definition)|exact wf_s]. }
  pose proof (compared_subst_definition_under_telescope scheme Σ insert compare_insert
    substitute no_constructor Γ Δ d.(decl_name) d.(decl_sort) d.(decl_type)
    left_value right_value T' (tSort s) (Sort.super s)
    domain_valid (wf_sort_super s wf_s) (telescope_comparison_left_sorts _ _ _ tail)
    right_at_left_domain values sort_under_definition same_definition) as changed_argument.
  rw -(telescope_comparison_length _ _ _ _ _ tail).
  eapply conv_Trans; [exact specialized_formed|exact instantiated_endpoints|exact changed_argument].
Qed.

(** Consume the oldest declaration of two compared telescopes. First use the
    left value in both sides of the telescope comparison. Then compare the
    right telescope's two instantiations, now at their own supplied values. *)
Lemma instantiate_oldest_telescope_comparison Γ d d' Δ Δ' left_value right_value T T' s s' :
  wf_sort Σ s -> wf_sort Σ s' -> compare_sort Σ Conv s s' ->
  related Γ [d] [d'] -> related (d :: Γ) Δ Δ' ->
  typed (Δ ++ d :: Γ) T (tSort s) ->
  typed (Δ' ++ d' :: Γ) T' (tSort s') ->
  compared (Δ ++ d :: Γ) T T' (tSort s) ->
  typed Γ left_value d.(decl_type) ->
  typed Γ right_value d'.(decl_type) ->
  compared Γ left_value right_value d.(decl_type) ->
  (forall body, d.(decl_body) = Some body -> left_value = body) ->
  (forall body, d'.(decl_body) = Some body -> right_value = body) ->
  related Γ (subst_context [left_value] 0 Δ) (subst_context [right_value] 0 Δ') ×
  compared (subst_context [left_value] 0 Δ ++ Γ)
    (subst [left_value] #|Δ| T) (subst [right_value] #|Δ'| T') (tSort s).
Proof.
  intros wf_s wf_s' result_sorts head tail left_checked right_checked endpoints
    left_value_checked right_value_checked values stores_left stores_right.
  split; [|now eapply compare_terminal_after_binder].
  pose proof (typing_wf_local _ _ _ _ _ left_checked) as left_formed.
  pose proof (typing_wf_local _ _ _ _ _ right_checked) as right_formed.
  pose proof (All_local_env_app_inv left_formed).1 as left_lower.
  pose proof (All_local_env_app_inv right_formed).1 as right_lower.
  pose proof (telescope_comparison_transport_right_to_left scheme Σ insert compare_insert no_constructor
    Γ [d] [d'] head left_lower right_lower).2.1 as head_transport.
  pose proof (head_transport Δ' _ _ right_checked) as right_checked_at_head.
  pose proof (typed_replace_head_by_value Γ Δ' d left_value _ _ left_value_checked
    stores_left right_checked_at_head) as right_checked_under_value.
  destruct (telescope_comparison_singleton_domain _ _ _ head)
    as [domain_valid [domain_sorted domains]].
  assert (right_at_left_domain : typed Γ right_value d.(decl_type)).
  { eapply type_Conv; [exact right_value_checked|exact domain_sorted|now apply conv_Sym]. }
  eapply (telescope_comparison_trans scheme Σ insert compare_insert no_constructor).
  - exact (telescope_comparison_subst scheme Σ substitute
      (fun Γ t u T checked => compare_subst Γ t u T checked)
      Γ d left_value Δ Δ' left_value_checked stores_left tail).
  - eapply (telescope_comparison_subst_definition scheme Σ insert compare_insert substitute
      no_constructor Γ Δ' d.(decl_name) d.(decl_sort) d.(decl_type)); try eassumption.
    + eapply telescope_comparison_right_sorts. exact tail.
    + exact (typing_wf_local _ _ _ _ _ right_checked_under_value).
Qed.
End TerminalComparison.

Local Lemma subst_context_accumulate σ a Δ :
  subst_context [a] 0 (subst_context σ 1 Δ) = subst_context (a :: σ) 0 Δ.
Proof.
  pose proof (f_equal (@List.rev context_decl) (subst_app_telescope [a] σ 0 (List.rev Δ))) as joined.
  rw !rev_subst_telescope !List.rev_involutive in joined.
  symmetry. exact joined.
Qed.

Local Lemma subst_telescope_next_index σ Δ :
  mapi_rec (fun k declaration => map_decl (subst σ (k + 0)) declaration) Δ 1 =
  subst_telescope σ 1 Δ.
Proof.
  unfold subst_telescope, mapi. rw mapi_rec_Sk.
  apply mapi_rec_ext. intros depth declaration member.
  now rw Nat.add_0_r Nat.add_1_r.
Qed.

Local Lemma subst_term_accumulate σ a n t :
  subst [a] n (subst σ (S n) t) = subst (a :: σ) n t.
Proof.
  pose proof (subst_app_simpl [a] σ n t) as joined.
  cbn [app length] in joined. now rw Nat.add_1_r in joined.
Qed.

Section AssembleComparedSpines.
Context {cf : checker_flags} (scheme : PElimEliminators.induction_hypothesis_scheme) (Σ : global_env_ext).
Local Abbreviation typed := (typing scheme Σ).
Local Abbreviation conv := (convSpec scheme (typing scheme) Σ).
Local Abbreviation related := (telescope_comparison scheme Σ).

Local Abbreviation compared := (convSpec0 scheme (typing scheme) Σ).
Context (insert : forall Γ t T, typed Γ t T ->
  typing_insert_pred scheme (Σ := Σ) Γ t T).
Context (compare_insert : forall Γ t u T, compared Γ t u T ->
  comparison_insert_pred scheme (Σ := Σ) Γ t u T).
Context (substitute : forall Γ t T, typed Γ t T ->
  typing_subst_pred scheme Σ Γ t T).
Context (compare_substitute : forall Γ t u T, compared Γ t u T ->
  comparison_subst_pred scheme Σ Γ t u T).
Context (no_constructor : forall pair mib idecl cdecl,
  declared_constructor Σ pair mib idecl cdecl -> False).

Local Lemma type_body_substituted Γ Δ d a T s :
  typed (Δ ++ d :: Γ) T (tSort s) ->
  typed Γ a d.(decl_type) ->
  (forall b, d.(decl_body) = Some b -> a = b) ->
  typed (subst_context [a] 0 Δ ++ Γ) (subst [a] #|Δ| T) (tSort s).
Proof.
  intros checked arg body. pose proof (typing_wf_local _ _ _ _ _ checked) as formed.
  pose proof (wf_local_subst_singleton _ _ substitute Γ Δ d a arg body formed) as result_formed.
  exact (substitute _ _ _ checked Γ Δ d a eq_refl arg body result_formed).
Qed.

Local Lemma advance_annotation_state Γ tel tel' σ σ' (d d' : context_decl) a a' T T' s s' :
  let D := subst_decl σ 0 d in
  let D' := subst_decl σ' 0 d' in
  let rest := subst_context σ 1 (List.rev tel) in
  let rest' := subst_context σ' 1 (List.rev tel') in
  let result := subst σ (S #|tel|) T in
  let result' := subst σ' (S #|tel'|) T' in
  wf_sort Σ s -> wf_sort Σ s' -> compare_sort Σ Conv s s' ->
  related Γ (rest ++ [D]) (rest' ++ [D']) ->
  typed (rest ++ D :: Γ) result (tSort s) ->
  typed (rest' ++ D' :: Γ) result' (tSort s') ->
  conv (rest ++ D :: Γ) result result' (tSort s) ->
  typed Γ a D.(decl_type) -> typed Γ a' D'.(decl_type) ->
  conv Γ a a' D.(decl_type) ->
  (forall b, D.(decl_body) = Some b -> a = b) ->
  (forall b, D'.(decl_body) = Some b -> a' = b) ->
  let next := subst_context (a :: σ) 0 (List.rev tel) in
  let next' := subst_context (a' :: σ') 0 (List.rev tel') in
  let B := subst (a :: σ) #|tel| T in
  let B' := subst (a' :: σ') #|tel'| T' in
  related Γ next next' ×
  typed (next ++ Γ) B (tSort s) ×
  typed (next' ++ Γ) B' (tSort s') ×
  conv (next ++ Γ) B B' (tSort s).
Proof.
  intros D D' rest rest' result result' wf_s wf_s' compare_s telescopes
    left_sort right_sort same_results left_value right_value compared_values left_body right_body
    next next' B B'.
  destruct (telescope_comparison_oldest _ _ _ _ _ _ _ telescopes) as [head tails].
  destruct (instantiate_oldest_telescope_comparison scheme Σ insert compare_insert substitute compare_substitute
    no_constructor Γ D D' rest rest' a a' result result' s s'
    wf_s wf_s' compare_s head tails left_sort right_sort same_results left_value right_value
    compared_values left_body right_body) as [advanced terminal].
  pose proof (type_body_substituted _ _ _ _ _ _ left_sort left_value left_body) as sorted_l.
  pose proof (type_body_substituted _ _ _ _ _ _ right_sort right_value right_body) as sorted_r.
  assert (rest_size : #|rest| = #|tel|).
  { unfold rest. now rw subst_context_length List.length_rev. }
  assert (rest'_size : #|rest'| = #|tel'|).
  { unfold rest'. now rw subst_context_length List.length_rev. }
  rw rest_size in terminal, sorted_l. rw rest'_size in terminal, sorted_r.
  unfold result, result' in terminal, sorted_l, sorted_r.
  rw !subst_term_accumulate in terminal, sorted_l, sorted_r.
  unfold rest, rest' in advanced, terminal, sorted_l, sorted_r.
  rw !subst_context_accumulate in advanced, terminal, sorted_l, sorted_r.
  exact (advanced, (sorted_l, (sorted_r, terminal))).
Qed.

(** Assemble annotation comparisons while walking checked argument lists.
    Every later annotation uses the distinct substitutions made by the
    arguments and let bodies on its own side. *)
Lemma telescope_spine_prefixes_from_instantiation Γ s s' T T' tel tel' σ σ' args args' :
  wf_sort Σ s -> wf_sort Σ s' -> compare_sort Σ Conv s s' ->
  related Γ (subst_context σ 0 (List.rev tel)) (subst_context σ' 0 (List.rev tel')) ->
  typed (subst_context σ 0 (List.rev tel) ++ Γ) (subst σ #|tel| T) (tSort s) ->
  typed (subst_context σ' 0 (List.rev tel') ++ Γ) (subst σ' #|tel'| T') (tSort s') ->
  conv (subst_context σ 0 (List.rev tel) ++ Γ) (subst σ #|tel| T) (subst σ' #|tel'| T') (tSort s) ->
  ctx_inst typed Γ args (subst_telescope σ 0 tel) ->
  ctx_inst typed Γ args' (subst_telescope σ' 0 tel') ->
  conv_ctx_inst conv Γ args args' (subst_telescope σ 0 tel) ->
  telescope_spine_prefixes scheme Σ Γ s s' T T' tel tel' σ σ' args args'.
Proof.
  intros wf_s wf_s' compare_s.
  induction tel as [|d tel ih] in tel', σ, σ', args, args' |- *.
  - intros contexts sorted sorted' compared left right aligned.
    destruct tel' as [|d' tel'].
    + cbn in left, right. depelim left. depelim right. exact tt.
    + pose proof (telescope_comparison_length _ _ _ _ _ contexts) as sizes.
      rw !subst_context_length !List.length_rev in sizes. discriminate.
  - intros contexts sorted sorted' compared left right aligned.
    destruct tel' as [|d' tel'].
    + pose proof (telescope_comparison_length _ _ _ _ _ contexts) as sizes.
      rw !subst_context_length !List.length_rev in sizes. discriminate.
    + assert (telescopes :
        related Γ (subst_context σ 1 (List.rev tel) ++ [subst_decl σ 0 d])
          (subst_context σ' 1 (List.rev tel') ++ [subst_decl σ' 0 d'])).
      { cbn [List.rev] in contexts. now rw !subst_context_oldest in contexts. }
      destruct (telescope_comparison_oldest _ _ _ _ _ _ _ telescopes) as [heads tails].
      clear tails.
      cbn [List.rev length] in sorted, sorted', compared.
      rw subst_context_oldest -app_assoc in sorted, compared.
      rw subst_context_oldest -app_assoc in sorted'.
      rw subst_telescope_cons in left, right, aligned.
      destruct d as [na [body|] A sd], d' as [na' [body'|] A' sd'];
        cbn [subst_decl map_decl decl_body decl_type decl_sort decl_name] in heads, sorted, sorted', compared, left, right, aligned.
      * depelim left. depelim right. depelim aligned.
        assert (closing_left : typed Γ (subst0 σ body) (subst0 σ A)).
        { pose proof (typing_wf_local _ _ _ _ _ sorted) as formed.
          exact (unlift_TermTyp (All_local_env_tip (All_local_env_app_inv formed).1).2). }
        assert (closing_right : typed Γ (subst0 σ' body') (subst0 σ' A')).
        { pose proof (typing_wf_local _ _ _ _ _ sorted') as formed.
          exact (unlift_TermTyp (All_local_env_tip (All_local_env_app_inv formed).1).2). }
        assert (bodies : conv Γ (subst0 σ body) (subst0 σ' body') (subst0 σ A)).
        { now depelim heads. }
        destruct (advance_annotation_state Γ tel tel' σ σ'
          (vdef na sd body A) (vdef na' sd' body' A') (subst0 σ body) (subst0 σ' body') T T' s s'
          wf_s wf_s' compare_s telescopes sorted sorted' compared closing_left closing_right bodies
          ltac:(intros b eq; now injection eq) ltac:(intros b eq; now injection eq))
          as [next [left_sorted [right_sorted results]]].
        cbn [telescope_spine_prefixes decl_body].
        assert (current_sorts : All (fun d : context_decl => wf_sort Σ d.(decl_sort))
          (subst_context σ 0 (List.rev (vdef na sd body A :: tel)))).
        { apply (telescope_comparison_left_sorts _ _ _ _ _ contexts). }
        split; [|split].
        -- rw subst_it_mkProd_or_LetIn -(subst_it_sort_of_prod σ 0 (List.rev (vdef na sd body A :: tel)) s).
           eapply type_annotated_prod; [exact current_sorts|exact wf_s|].
           cbn [List.rev length].
           rw subst_context_oldest. unfold app_context. rw -app_assoc List.length_app /= Nat.add_1_r List.length_rev Nat.add_0_r.
           exact sorted.
        -- assert (tail_sorts : All (fun d : context_decl => wf_sort Σ d.(decl_sort))
             (subst_context σ 1 (List.rev tel))).
           { cbn [List.rev] in current_sorts. rw subst_context_oldest in current_sorts.
             exact (All_app current_sorts).1. }
           rw -(subst_it_sort_of_prod σ 1 (List.rev tel) s).
           now apply wf_sort_annotated_prod.
        -- apply (ih tel' (subst0 σ body :: σ) (subst0 σ' body' :: σ') args args');
             try assumption.
           ++ now rw (subst_app_telescope [subst0 σ body] σ 0 tel).
           ++ rw (subst_app_telescope [subst0 σ' body'] σ' 0 tel').
              now rw subst_telescope_next_index in right.
           ++ now rw (subst_app_telescope [subst0 σ body] σ 0 tel).
      * exfalso. now depelim heads.
      * exfalso. now depelim heads.
      * depelim left. depelim right. depelim aligned.
        change (typed Γ i (subst0 σ A)) in t0.
        change (typed Γ i0 (subst0 σ' A')) in t1.
        destruct (advance_annotation_state Γ tel tel' σ σ'
          (vass na sd A) (vass na' sd' A') i i0 T T' s s'
          wf_s wf_s' compare_s telescopes sorted sorted' compared t0 t1 c
          ltac:(discriminate) ltac:(discriminate))
          as [next [left_sorted [right_sorted results]]].
        cbn [telescope_spine_prefixes decl_body decl_type].
        split; [exact contexts|]. split.
        -- cbn [List.rev length]. unfold app_context.
           now rw subst_context_oldest -app_assoc.
        -- split; [exact c|].
           apply (ih tel' (i :: σ) (i0 :: σ') inst inst0); try assumption.
           ++ now rw (subst_app_telescope [i] σ 0 tel).
           ++ rw (subst_app_telescope [i0] σ' 0 tel'). now rw subst_telescope_next_index in right.
           ++ now rw (subst_app_telescope [i] σ 0 tel).
Qed.

Local Lemma subst_context_nil k (Δ : context) : subst_context [] k Δ = Δ.
Proof.
  pose proof (rev_subst_telescope [] k (List.rev Δ)) as reversed.
  now rw subst_telescope_empty !List.rev_involutive in reversed.
Qed.

(** Apply comparable heads along their own related telescopes, retaining the
    annotated applications and their left result type. *)
Lemma cumul_app_spine_related Γ s s' T T' Δ Δ' args args' f f' :
  wf_sort Σ s -> wf_sort Σ s' -> compare_sort Σ Conv s s' ->
  related Γ Δ Δ' ->
  typed (Γ ,,, Δ) T (tSort s) -> typed (Γ ,,, Δ') T' (tSort s') ->
  conv (Γ ,,, Δ) T T' (tSort s) ->
  ctx_inst typed Γ args (List.rev Δ) ->
  ctx_inst typed Γ args' (List.rev Δ') ->
  conv_ctx_inst conv Γ args args' (List.rev Δ) ->
  compared Γ f f' (it_mkProd_or_LetIn Δ s T) ->
  ∑ τ, spine_substitution (List.rev Δ) args [] = Some τ ×
    compared Γ (mkApps f (app_spine Δ s T args))
      (mkApps f' (app_spine Δ' s' T' args')) (subst0 τ T).
Proof.
  intros wf_s wf_s' same_s contexts left right results
    left_arguments right_arguments arguments heads.
  eapply cumul_app_spine_comparison; [| |exact heads].
  - intros lower na sd b A B q sorted.
    exact (typing_subst0_definition scheme Σ substitute lower na sd A b B (tSort q) sorted).
  - apply app_spine_comparison_of_prefixes; [exact wf_s|exact wf_s'|exact same_s|].
    eapply telescope_spine_prefixes_from_instantiation; try eassumption;
      now rw ?subst_context_nil ?subst_telescope_empty ?subst_empty ?List.rev_involutive.
Qed.
End AssembleComparedSpines.

Section TelescopePrefixSpecialization.
Context {cf : checker_flags} (scheme : PElimEliminators.induction_hypothesis_scheme) (Σ : global_env_ext).
Local Abbreviation typed := (typing scheme Σ).
Local Abbreviation compared := (convSpec0 scheme (typing scheme) Σ).
Local Abbreviation conv Γ := (compared Γ).
Local Abbreviation local := (All_local_env (lift_typing1 typed)).
Local Abbreviation related := (telescope_comparison scheme Σ).
Context (insert : forall Γ t T, typed Γ t T -> typing_insert_pred scheme (Σ := Σ) Γ t T).
Context (compare_insert : forall Γ t u T, compared Γ t u T ->
  comparison_insert_pred scheme (Σ := Σ) Γ t u T).
Context (substitute : forall Γ t T, typed Γ t T -> typing_subst_pred scheme Σ Γ t T).
Context (compare_substitute : forall Γ t u T, compared Γ t u T ->
  comparison_subst_pred scheme Σ Γ t u T).
Context (no_constructor : forall pair mib idecl cdecl,
  declared_constructor Σ pair mib idecl cdecl -> False).

(** Use the same binder-by-binder comparison as dependent application,
    discarding the result comparison since a prefix only exposes a telescope. *)
Local Lemma specialize_related_binder Γ d d' Δ Δ' v v' :
  related Γ (Δ ++ [d]) (Δ' ++ [d']) ->
  local (Δ ++ d :: Γ) ->
  local (Δ' ++ d' :: Γ) ->
  typed Γ v d.(decl_type) -> typed Γ v' d'.(decl_type) ->
  conv Γ v v' d.(decl_type) ->
  (forall b, d.(decl_body) = Some b -> v = b) ->
  (forall b, d'.(decl_body) = Some b -> v' = b) ->
  related Γ (subst_context [v] 0 Δ) (subst_context [v'] 0 Δ') ×
    local (subst_context [v] 0 Δ ++ Γ) × local (subst_context [v'] 0 Δ' ++ Γ).
Proof.
  intros contexts formed formed' checked checked' values stored stored'.
  destruct (telescope_comparison_oldest _ _ _ _ _ _ _ contexts) as [heads tails].
  pose proof (wf_sort_type1 (Σ := Σ)) as sort_valid.
  pose proof (wf_sort_super _ sort_valid) as result_sort_valid.
  pose proof (type_Sort scheme Σ _ _ formed sort_valid) as sorted.
  pose proof (type_Sort scheme Σ _ _ formed' sort_valid) as sorted'.
  pose proof (instantiate_oldest_telescope_comparison scheme Σ insert compare_insert substitute
    compare_substitute no_constructor Γ d d' Δ Δ' v v' _ _ _ _
    result_sort_valid result_sort_valid (compare_sort_refl _ _ _) heads tails
    sorted sorted' (conv_Refl scheme _ _ _ _ _ sorted) checked checked' values stored stored').1
    as new_contexts.
  split; [exact new_contexts|]. split.
  - exact (wf_local_subst_singleton scheme Σ substitute Γ Δ d v checked stored formed).
  - exact (wf_local_subst_singleton scheme Σ substitute Γ Δ' d' v' checked' stored' formed').
Qed.

(** Consume only the paired prefix, carrying its accumulated substitutions
    into the dependent suffixes. This includes substitution of local
    definitions, which do not consume an argument. *)
Local Lemma telescope_comparison_specialize_prefix_acc Γ prefix prefix' tail tail'
    args args' σ σ' θ θ' :
  #|prefix| = #|prefix'| ->
  related Γ (subst_context σ 0 (tail ++ List.rev prefix))
    (subst_context σ' 0 (tail' ++ List.rev prefix')) ->
  local (subst_context σ 0 (tail ++ List.rev prefix) ++ Γ) ->
  local (subst_context σ' 0 (tail' ++ List.rev prefix') ++ Γ) ->
  ctx_inst typed Γ args (subst_telescope σ 0 prefix) ->
  ctx_inst typed Γ args' (subst_telescope σ' 0 prefix') ->
  conv_ctx_inst (fun Δ => conv Δ) Γ args args' (subst_telescope σ 0 prefix) ->
  spine_substitution prefix args σ = Some θ ->
  spine_substitution prefix' args' σ' = Some θ' ->
  related Γ (subst_context θ 0 tail) (subst_context θ' 0 tail').
Proof.
  induction prefix as [|d prefix ih] in prefix', args, args', σ, σ', θ, θ' |- *.
  - destruct prefix' as [|d' prefix']; [|discriminate].
    intros _ contexts formed formed' left right aligned made made'.
    cbn [subst_telescope mapi] in left, right.
    depelim left. depelim right.
    cbn [spine_substitution] in made, made'.
    injection made as <-. injection made' as <-.
    now rw !app_nil_r in contexts.
  - destruct prefix' as [|d' prefix']; [discriminate|].
    intros [= same_length] contexts formed formed' left right aligned made made'.
    cbn [List.rev] in contexts, formed, formed'.
    rw (app_assoc tail (List.rev prefix) [d]) subst_context_oldest in formed, contexts.
    rw (app_assoc tail' (List.rev prefix') [d']) subst_context_oldest in formed', contexts.
    rw -app_assoc in formed. rw -app_assoc in formed'.
    rw subst_telescope_cons in left, right, aligned.
    destruct (telescope_comparison_oldest _ _ _ _ _ _ _ contexts) as [heads tails].
    clear tails.
    destruct d as [na [body|] A sd], d' as [na' [body'|] A' sd'];
      cbn [subst_decl map_decl decl_body decl_type decl_sort decl_name] in heads, contexts, formed, formed',
        left, right, aligned;
      try solve [exfalso; now depelim heads].
    + depelim left. depelim right. depelim aligned.
      assert (value_checked : typed Γ (subst0 σ body) (subst0 σ A))
        by exact (unlift_TermTyp (All_local_env_tip (All_local_env_app_inv formed).1).2).
      assert (value_checked' : typed Γ (subst0 σ' body') (subst0 σ' A'))
        by exact (unlift_TermTyp (All_local_env_tip (All_local_env_app_inv formed').1).2).
      assert (values : conv Γ (subst0 σ body) (subst0 σ' body') (subst0 σ A))
        by now depelim heads.
      destruct (specialize_related_binder _ _ _ _ _ _ _ contexts formed formed'
        value_checked value_checked' values ltac:(intros b [= <-]; reflexivity)
        ltac:(intros b [= <-]; reflexivity)) as [next [next_formed next_formed']].
      rw !subst_context_accumulate in next, next_formed, next_formed'.
      apply (ih prefix' args args' (subst0 σ body :: σ) (subst0 σ' body' :: σ') θ θ');
        try assumption.
      * now rw (subst_app_telescope [subst0 σ body] σ 0 prefix).
      * rw (subst_app_telescope [subst0 σ' body'] σ' 0 prefix').
        now rw subst_telescope_next_index in right.
      * now rw (subst_app_telescope [subst0 σ body] σ 0 prefix).
    + depelim left. depelim right. depelim aligned.
      change (typed Γ i (subst0 σ A)) in t0.
      change (typed Γ i0 (subst0 σ' A')) in t1.
      destruct (specialize_related_binder _ _ _ _ _ _ _ contexts formed formed'
        t0 t1 c ltac:(discriminate) ltac:(discriminate))
        as [next [next_formed next_formed']].
      rw !subst_context_accumulate in next, next_formed, next_formed'.
      apply (ih prefix' inst inst0 (i :: σ) (i0 :: σ') θ θ'); try assumption.
      * now rw (subst_app_telescope [i] σ 0 prefix).
      * rw (subst_app_telescope [i0] σ' 0 prefix'). now rw subst_telescope_next_index in right.
      * now rw (subst_app_telescope [i] σ 0 prefix).
Qed.

(** Comparable arguments supplied to the parameter prefix leave comparable
    dependent suffixes under their own parameter substitutions. *)
Lemma telescope_comparison_specialize_prefix Γ prefix prefix' tail tail' args args' θ θ' :
  #|prefix| = #|prefix'| ->
  related Γ (tail ++ List.rev prefix) (tail' ++ List.rev prefix') ->
  local (tail ++ List.rev prefix ++ Γ) ->
  local (tail' ++ List.rev prefix' ++ Γ) ->
  ctx_inst typed Γ args prefix ->
  ctx_inst typed Γ args' prefix' ->
  conv_ctx_inst (fun Δ => conv Δ) Γ args args' prefix ->
  spine_substitution prefix args [] = Some θ ->
  spine_substitution prefix' args' [] = Some θ' ->
  related Γ (subst_context θ 0 tail) (subst_context θ' 0 tail').
Proof.
  intros same_length contexts formed formed' left right aligned made made'.
  apply (telescope_comparison_specialize_prefix_acc Γ prefix prefix' tail tail'
    args args' [] [] θ θ'); try solve [now rw ?subst_context_nil ?subst_telescope_empty];
    now rw subst_context_nil -app_assoc.
Qed.
End TelescopePrefixSpecialization.
