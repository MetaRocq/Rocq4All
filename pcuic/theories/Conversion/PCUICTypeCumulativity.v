(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICNormalCertificate PCUICNormalSound
  PCUICNormalComplete PCUICNormalInjectivity PCUICNormalComparisonInduction
  PCUICNormalCumulativity PCUICNormalFormEquality PCUICNormalRenaming
  PCUICAnnotatedTypingUnique PCUICConversionChain.
From Stdlib Require Import ssreflect ssrbool Lia.
Import TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** A normalization-based specification of subtyping between types that are
    sorted by the existing exact typing relation. Certificates occur only in
    [Prop]. This is not a new typing rule, nor a raw-term checking algorithm.
    In particular, terms requiring subsumption inside an application are not
    made typable by this definition. *)
Inductive type_cumul {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (Γ : context) (A B : term) : Prop :=
| type_cumul_intro n m s t :
    deep_type Σ Γ A n s -> deep_type Σ Γ B m t ->
    normal_form_leqb Σ n m = true -> type_cumul Σ Γ A B.

Section Certificates.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}.

Lemma type_cumul_boundary {Γ A B} : type_cumul Σ Γ A B ->
  ∥ (∑ s, typing Σ Γ A (tSort s)) × (∑ t, typing Σ Γ B (tSort t)) ∥.
Proof.
  intros [n m s t left right ordered]. constructor. split.
  - exists s. exact (deep_type_has_type Σ _ _ _ _ left).
  - exists t. exact (deep_type_has_type Σ _ _ _ _ right).
Qed.

Lemma type_cumul_refl_certificate {Γ A n s} :
  deep_type Σ Γ A n s -> type_cumul Σ Γ A A.
Proof. intro h. econstructor; [exact h|exact h|apply normal_form_leqb_refl]. Qed.

Lemma type_whnf_certificate {Γ A n s} :
  typing Σ Γ A (tSort s) -> whnf Σ Γ A ->
  deep_type_whnf Σ Γ A n s -> deep_type Σ Γ A n s.
Proof.
  intros typed stopped head. eapply dn_type_red; [|exact head].
  destruct (typing_head_typing typed) as [H [[principal typedH] _]].
  eapply dn_red_type; [exact typed|apply dn_red_refl|exact stopped|exact principal|].
  now apply cumul_Refl.
Qed.

Lemma type_sort_certificate {Γ s} : wf_local Σ Γ -> wf_sort Σ s ->
  deep_type Σ Γ (tSort s) (nfSort s) (Sort.super s).
Proof.
  intros local valid. pose proof (type_Sort Σ Γ s local valid) as typed.
  eapply type_whnf_certificate; [exact typed|apply dn_whnf_sort|].
  apply dn_type_sort; [exact typed|apply normal_sort_eqb_leqb, normal_sort_eqb_refl].
Qed.

Lemma type_cumul_sort {Γ s t} :
  wf_local Σ Γ -> wf_sort Σ s -> wf_sort Σ t ->
  leq_sort Σ s t -> type_cumul Σ Γ (tSort s) (tSort t).
Proof.
  intros local valid valid' ordered. econstructor.
  - exact (type_sort_certificate local valid).
  - exact (type_sort_certificate local valid').
  - apply normal_sort_leqb_spec. exact ordered.
Qed.
End Certificates.

Section CertificateIndependence.
Context {cf : checker_flags} {gc : GuardChecker}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.
Context (wfΣ : wf Σ) (normalizes : DeepNormalizationIn Σ) (injective : Property1 Σ).

Local Lemma type_equal_form_sorts {Γ A B n m s t}
    (left : deep_type Σ Γ A n s) (right : deep_type Σ Γ B m t) :
  normal_form_eqb Σ n m = true -> eq_sort Σ s t.
Proof.
  intro equal.
  pose proof (normal_derivation_comparison_sound wfΣ _ left
    Γ Γ A B m s t
    (normal_ctx_bridge_refl (typing_wf_local (deep_type_has_type Σ _ _ _ _ left)))
    left right equal) as converted.
  exact (sort_of_type_unique wfΣ normalizes injective
    (cumul_typing wfΣ _ _ _ _ _ converted).2 (deep_type_has_type Σ _ _ _ _ right)).
Qed.

Local Lemma type_product_sort_index {Γ A r sa sb a b s}
    (cert : deep_type Σ Γ A (nfProd r sa sb a b) s) :
  normal_sort_eqb Σ s (Sort.sort_of_product sa sb) = true.
Proof.
  destruct (deep_type_reduction_certificate Σ _ _ _ _ cert) as [T [red head]].
  destruct (deep_type_whnf_product_inv _ _ _ _ _ _ _ _ head)
    as [na [X [Y [node [relevance [typed [sorts rest]]]]]]].
  exact sorts.
Qed.

(** Promotion also respects the sorts assigned to the compared types. This
    is the invariant needed when a future checking rule changes the expected
    universe while retaining annotated product nodes. *)
Theorem type_cumul_certificate_sorts {Γ A B n m s t}
    (left : deep_type Σ Γ A n s) (right : deep_type Σ Γ B m t) :
  normal_form_leqb Σ n m = true -> leq_sort Σ s t.
Proof.
  intro ordered. destruct n;
    try solve [apply eq_leq_sort; eapply type_equal_form_sorts; eassumption].
  - destruct m; cbn [normal_form_leqb normal_form_eqb] in ordered; try discriminate.
    pose proof (normal_derivation_sort_index Σ _ left) as ls.
    pose proof (normal_derivation_sort_index Σ _ right) as rs.
    apply normal_sort_eqb_spec in ls, rs.
    etransitivity; [apply eq_leq_sort; exact ls|].
    etransitivity; [apply leq_sort_super; now apply normal_sort_leqb_spec|].
    apply eq_leq_sort. symmetry. exact rs.
  - destruct m; cbn [normal_form_leqb normal_form_eqb] in ordered; try discriminate.
    repeat match goal with h : (_ && _) = true |- _ =>
      apply andb_true_iff in h; destruct h end.
    pose proof (type_product_sort_index left) as ls.
    pose proof (type_product_sort_index right) as rs.
    apply normal_sort_eqb_spec in ls, rs.
    etransitivity; [apply eq_leq_sort; exact ls|].
    etransitivity; [eapply leq_sort_product_mon|apply eq_leq_sort; symmetry; exact rs].
    + apply eq_leq_sort. now apply normal_sort_eqb_spec.
    + now apply normal_sort_leqb_spec.
Qed.

(** Any pair of supplied certificates decides the same proposition, including
    rejection. Neither the normal forms nor their assigned sorts are fixed by
    the definition of [type_cumul]. *)
Theorem type_cumul_spec {Γ A B n m s t}
    (left : deep_type Σ Γ A n s) (right : deep_type Σ Γ B m t) :
  normal_form_leqb Σ n m = true <-> type_cumul Σ Γ A B.
Proof.
  split; [intro h; econstructor; eassumption|].
  intros [n' m' s' t' left' right' ordered].
  pose proof (deep_type_unique wfΣ normalizes injective left left').1 as ea.
  pose proof (deep_type_unique wfΣ normalizes injective right right').1 as eb.
  now rw (normal_form_leqb_compat Σ _ _ _ _ ea eb).
Qed.

Corollary type_cumul_reject {Γ A B n m s t}
    (left : deep_type Σ Γ A n s) (right : deep_type Σ Γ B m t) :
  normal_form_leqb Σ n m = false <-> ~ type_cumul Σ Γ A B.
Proof.
  rw -(type_cumul_spec left right).
  destruct (normal_form_leqb Σ n m); intuition discriminate.
Qed.

Corollary type_cumul_sorts {Γ A B s t}
    (typed : typing Σ Γ A (tSort s)) (typed' : typing Σ Γ B (tSort t)) :
  type_cumul Σ Γ A B -> leq_sort Σ s t.
Proof.
  intro ordered.
  destruct (comparison_type_normalization wfΣ normalizes typed) as [n left].
  destruct (comparison_type_normalization wfΣ normalizes typed') as [m right].
  exact (type_cumul_certificate_sorts left right
    (proj2 (type_cumul_spec left right) ordered)).
Qed.

Lemma type_cumul_refl {Γ A s} :
  typing Σ Γ A (tSort s) -> type_cumul Σ Γ A A.
Proof.
  intro typed. destruct (comparison_type_normalization wfΣ normalizes typed) as [n cert].
  exact (type_cumul_refl_certificate cert).
Qed.

Lemma type_cumul_trans {Γ A B C} :
  type_cumul Σ Γ A B -> type_cumul Σ Γ B C -> type_cumul Σ Γ A C.
Proof.
  intros [n m s t left middle h] [m' p t' u middle' right h'].
  econstructor; [exact left|exact right|].
  eapply normal_form_leqb_trans; [exact h|].
  eapply normal_form_leqb_trans; [|exact h'].
  apply normal_form_eqb_leqb.
  exact (deep_type_unique wfΣ normalizes injective middle middle').1.
Qed.

(** Mutual subtyping recovers existing conversion; promotion is not silently
    installed as a new equality rule. *)
Lemma type_cumul_antisym {Γ A B n s}
    (left : deep_type Σ Γ A n s) :
  type_cumul Σ Γ A B -> type_cumul Σ Γ B A ->
  ∥ cumulSpec0 typing Σ Γ Conv A B (tSort s) ∥.
Proof.
  intros ab ba. pose proof ab as ab0. destruct ab as [n' m s' t left' right h].
  pose proof (proj2 (type_cumul_spec left right) ab0) as forward.
  pose proof (proj2 (type_cumul_spec right left) ba) as backward.
  pose proof (normal_form_leqb_antisym Σ _ _ forward backward) as equal.
  constructor. exact (normal_derivation_comparison_sound wfΣ _ left
    Γ Γ A B m s t
    (normal_ctx_bridge_refl (typing_wf_local (deep_type_has_type Σ _ _ _ _ left)))
    left right equal).
Qed.

Lemma type_cumul_sort_iff {Γ s t}
    (local : wf_local Σ Γ) (valid : wf_sort Σ s) (valid' : wf_sort Σ t) :
  type_cumul Σ Γ (tSort s) (tSort t) <-> leq_sort Σ s t.
Proof.
  rw -(type_cumul_spec (type_sort_certificate local valid)
    (type_sort_certificate local valid')).
  apply normal_sort_leqb_spec.
Qed.

(** Codomains may grow, together with their stored sorting annotations. The
    domain and binder are shared; transporting a changed domain is separate. *)
Lemma type_cumul_prod {Γ na A B B' sa sb sb'} :
  lift_typing typing Σ Γ (j_vass_s na A sa) ->
  typing Σ (Γ ,, vass na sa A) B (tSort sb) ->
  typing Σ (Γ ,, vass na sa A) B' (tSort sb') ->
  leq_sort Σ sb sb' -> type_cumul Σ (Γ ,, vass na sa A) B B' ->
  type_cumul Σ Γ (tProd na sa sb A B) (tProd na sa sb' A B').
Proof.
  intros binder body body' sorts ordered.
  destruct (comparison_type_normalization wfΣ normalizes (unlift_TypUniv binder))
    as [a domain].
  destruct (comparison_type_normalization wfΣ normalizes body) as [b codomain].
  destruct (comparison_type_normalization wfΣ normalizes body') as [b' codomain'].
  pose proof (type_Prod Σ Γ na A B sa sb binder body) as product.
  pose proof (type_Prod Σ Γ na A B' sa sb' binder body') as product'.
  assert (left : deep_type Σ Γ (tProd na sa sb A B)
    (nfProd na.(binder_relevance) sa sb a b) (Sort.sort_of_product sa sb)).
  { eapply type_whnf_certificate; [exact product|apply dn_whnf_prod|].
    apply dn_type_prod; [exact product|apply normal_sort_eqb_refl|exact domain|exact codomain]. }
  assert (right : deep_type Σ Γ (tProd na sa sb' A B')
    (nfProd na.(binder_relevance) sa sb' a b') (Sort.sort_of_product sa sb')).
  { eapply type_whnf_certificate; [exact product'|apply dn_whnf_prod|].
    apply dn_type_prod; [exact product'|apply normal_sort_eqb_refl|exact domain|exact codomain']. }
  econstructor; [exact left|exact right|]. cbn [normal_form_leqb].
  rw eqb_refl normal_sort_eqb_refl normal_form_eqb_refl.
  rw (proj2 (normal_sort_leqb_spec Σ sb sb') sorts).
  exact (proj2 (type_cumul_spec codomain codomain') ordered).
Qed.
End CertificateIndependence.

Section ConversionCompatibility.
Context {cf : checker_flags} {gc : GuardChecker}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.
Context (wfΣ : wf Σ) (normalizes : DeepNormalizationIn Σ) (injective : Property1 Σ)
  (heads : DeclarativeComparisonInjectivity Σ).

Lemma type_cumul_conversion {Γ A B s} :
  cumulSpec0 typing Σ Γ Conv A B (tSort s) -> type_cumul Σ Γ A B.
Proof.
  intro converted. destruct (cumul_typing wfΣ _ _ _ _ _ converted) as [typed typed'].
  destruct (comparison_type_normalization wfΣ normalizes typed) as [n left].
  destruct (comparison_type_normalization wfΣ normalizes typed') as [m right].
  econstructor; [exact left|exact right|]. apply normal_form_eqb_leqb.
  destruct (joint_comparison_induction wfΣ normalizes injective heads (S (nf_size n)))
    as [types rest].
  exact (types n (Nat.lt_succ_diag_r _) Γ Γ A B m s s s
    (normal_ctx_bridge_refl (typing_wf_local typed)) left right converted).
Qed.

Lemma type_cumul_conversion_compat {Γ A A' B B' s t} :
  cumulSpec0 typing Σ Γ Conv A A' (tSort s) ->
  cumulSpec0 typing Σ Γ Conv B B' (tSort t) ->
  (type_cumul Σ Γ A B <-> type_cumul Σ Γ A' B').
Proof.
  intros ea eb. split; intro ordered.
  - eapply type_cumul_trans; [exact wfΣ|exact normalizes|exact injective| |].
    + eapply type_cumul_conversion. apply cumul_Sym. exact ea.
    + eapply type_cumul_trans; [exact wfΣ|exact normalizes|exact injective|exact ordered|].
      eapply type_cumul_conversion. exact eb.
  - eapply type_cumul_trans; [exact wfΣ|exact normalizes|exact injective| |].
    + eapply type_cumul_conversion. exact ea.
    + eapply type_cumul_trans; [exact wfΣ|exact normalizes|exact injective|exact ordered|].
      eapply type_cumul_conversion. apply cumul_Sym. exact eb.
Qed.

Lemma type_cumul_chain {Γ A B} (chain : Chain Σ Γ A B) :
  forall s, typing Σ Γ A (tSort s) -> type_cumul Σ Γ A B.
Proof.
  induction chain as [A|A B C [s converted] chain IH]; intros u typed.
  - exact (type_cumul_refl wfΣ normalizes typed).
  - eapply type_cumul_trans; [exact wfΣ|exact normalizes|exact injective| |].
    + exact (type_cumul_conversion converted).
    + exact (IH s (cumul_typing wfΣ _ _ _ _ _ converted).2).
Qed.
End ConversionCompatibility.

(** An outer checking judgment for the existing exact language. It deliberately
    does not add recursive subsumption to [typing]. *)
Definition cumulative_check {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ t B : Prop :=
  exists A, ∥ typing Σ Γ t A ∥ /\ type_cumul Σ Γ A B.

Section Checking.
Context {cf : checker_flags} {gc : GuardChecker}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.
Context (wfΣ : wf Σ) (normalizes : DeepNormalizationIn Σ) (injective : Property1 Σ)
  (heads : DeclarativeComparisonInjectivity Σ).

(** Once inference has provided an exact type and both types have certified
    normal forms, the finite comparison decides checking, in both directions.
    Uniqueness of exact typing makes the answer independent of the inferred
    representative. It is not asserted for a future typing relation with
    recursive subsumption. *)
Theorem cumulative_check_spec {Γ t A B n m s u}
    (typed : typing Σ Γ t A)
    (source : deep_type Σ Γ A n s) (target : deep_type Σ Γ B m u) :
  normal_form_leqb Σ n m = true <-> cumulative_check Σ Γ t B.
Proof.
  rw (type_cumul_spec wfΣ normalizes injective source target). split.
  - intro ordered. exists A. split; [now constructor|exact ordered].
  - intros [A' [[typed'] ordered]].
    eapply type_cumul_trans; [exact wfΣ|exact normalizes|exact injective| |exact ordered].
    exact (type_cumul_chain wfΣ normalizes injective heads
      (typing_unique wfΣ Γ t A A' typed typed') s
      (deep_type_has_type Σ _ _ _ _ source)).
Qed.

Corollary cumulative_check_reject {Γ t A B n m s u}
    (typed : typing Σ Γ t A)
    (source : deep_type Σ Γ A n s) (target : deep_type Σ Γ B m u) :
  normal_form_leqb Σ n m = false <-> ~ cumulative_check Σ Γ t B.
Proof.
  rw -(cumulative_check_spec typed source target).
  destruct (normal_form_leqb Σ n m); intuition discriminate.
Qed.

Definition cumulative_check_dec {Γ t A B n m s u}
    (typed : typing Σ Γ t A)
    (source : deep_type Σ Γ A n s) (target : deep_type Σ Γ B m u) :
  {cumulative_check Σ Γ t B} + {~ cumulative_check Σ Γ t B}.
Proof.
  destruct (normal_form_leqb Σ n m) eqn:answer.
  - left. exact (proj1 (cumulative_check_spec typed source target) answer).
  - right. exact (proj1 (cumulative_check_reject typed source target) answer).
Defined.

Lemma cumulative_check_widen {Γ t A B} :
  cumulative_check Σ Γ t A -> type_cumul Σ Γ A B -> cumulative_check Σ Γ t B.
Proof.
  intros [C [typed ca]] ab. exists C. split; [exact typed|].
  exact (type_cumul_trans wfΣ normalizes injective ca ab).
Qed.
End Checking.
