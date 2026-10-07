(* Distributed under the terms of the MIT license. *)
(** * Certified case comparison

    Empty SProp eliminations compare independently of their proof scrutinees.
    Shared predicate annotations use normalization uniqueness. Differing
    return types are compared in the structural type and neutral spine
    fragments. No certified comparison contract is used. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICGlobalEnv PCUICAnnotatedCumulTyping PCUICRenameTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete
  PCUICNormalFormEquality PCUICNormalStructuralComplete PCUICNormalAppInjectivity.
From Stdlib Require Import ssreflect ssrbool.
Import TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Change only the predicate return term; its telescope and universe data
    are kept, so the two returns are checked in the same context. *)
Definition predicate_with_return (p : predicate term) (r : term) : predicate term :=
  {| pparams := p.(pparams); pindices := p.(pindices); psort := p.(psort);
     puinst := p.(puinst); pcontext := p.(pcontext); preturn := r |}.

Lemma typing_case_scrutinee {cf : checker_flags} {Σ Γ ci p c brs T} :
  typing Σ Γ (tCase ci p c brs) T ->
  typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))).
Proof.
  intro typed. depind typed; [|eauto].
  match goal with
  | side : case_side_conditions _ _ _ _ _ _ _ _ _ _ _ |- _ => destruct side
  end.
  subst indices. assumption.
Qed.

Section CaseComparison.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ).

Theorem neutral_case_empty_proof_scrutinees_comparison
    {Γ ci p c c' n m A B s s' md id} :
  declared_inductive Σ ci.(ci_ind) md id ->
  id.(ind_ctors) = [] -> id.(ind_relevance) = Irrelevant ->
  deep_neutral Σ Γ (tCase ci p c []) n A s ->
  deep_neutral Σ Γ (tCase ci p c' []) m B s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros declared empty irrelevant left right.
  destruct (normal_derivation_neutral_case_empty wfΣ _ left _ _ declared empty irrelevant)
    as (np & nctx & nret & nc & shape).
  destruct (normal_derivation_neutral_case_empty wfΣ _ right _ _ declared empty irrelevant)
    as (mp & mctx & mret & mc & shape'). subst n m.
  destruct (normal_derivation_neutral_case_empty_inv wfΣ declared irrelevant left)
    as (ci0 & p0 & c0 & md0 & id0 & nI0 & node0 & _ & _ & _ & _ & _ &
      declared0 & _ & _ & _ & side0 & branches0 & args0 & context0 & return0 & scrutinee0).
  destruct (normal_derivation_neutral_case_empty_inv wfΣ declared irrelevant right)
    as (ci1 & p1 & c1 & md1 & id1 & nI1 & node1 & _ & _ & _ & _ & _ &
      declared1 & _ & _ & _ & side1 & branches1 & args1 & context1 & return1 & scrutinee1).
  noconf node0. noconf node1.
  pose proof declared0 as decl0. pose proof declared1 as decl1.
  unshelve eapply declared_inductive_to_gen in decl0, decl1; tea.
  destruct (declared_inductive_inj decl0 decl1) as [<- <-].
  pose (typeUnique := fun Γ A n m s s'
    (l : deep_type Σ Γ A n s) (r : deep_type Σ Γ A m s') =>
    (deep_type_unique wfΣ hNorm hInj l r).1).
  pose (termUnique := fun Γ t A n m nA mA s s'
    (l : deep_normal Σ Γ t n A nA s) (r : deep_normal Σ Γ t m A mA s') =>
    (deep_normal_unique wfΣ hNorm hInj l r).1).
  pose proof (args_unique_of_term_unique termUnique _ _ _ _ _ args0 args1) as ep.
  pose proof (context_unique_of_type_term_unique typeUnique termUnique
    _ _ _ _ context0 context1) as ectx.
  pose proof (deep_type_unique wfΣ hNorm hInj return0 return1).1 as eret.
  assert (ec : normal_form_eqb Σ nc mc = true).
  { eapply (complete_proof_case wfΣ hNorm hInj);
      [| |exact scrutinee0|exact scrutinee1]. all: reflexivity. }
  cbn [normal_form_eqb].
  now rw !eqb_refl !normal_sort_eqb_refl
    (normal_form_eqb_refl _ (normal_instance p.(puinst))) ep ectx eret ec.
Qed.

(** A local case step: only the return-type comparison remains a child
    obligation. Parameters and contexts have the same source, and both
    scrutinees are proofs of the same empty proposition. *)
Lemma neutral_case_empty_return_comparison
    {Γ ci p r' c c' np nctx nret nc m A B s s' md id} :
  declared_inductive Σ ci.(ci_ind) md id ->
  id.(ind_ctors) = [] -> id.(ind_relevance) = Irrelevant ->
  (forall mret R R',
    deep_type Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      p.(preturn) nret R ->
    deep_type Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) r' mret R' ->
    normal_form_eqb Σ nret mret = true) ->
  deep_neutral Σ Γ (tCase ci p c [])
    (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
      (normal_instance p.(puinst)) np nctx nret nfNil nc nfNil) A s ->
  deep_neutral Σ Γ (tCase ci (predicate_with_return p r') c' []) m B s' ->
  normal_form_eqb Σ
    (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
      (normal_instance p.(puinst)) np nctx nret nfNil nc nfNil) m = true.
Proof.
  intros declared empty irrelevant compareReturn left right.
  destruct (normal_derivation_neutral_case_empty wfΣ _ right _ _ declared empty irrelevant)
    as (mp & mctx & mret & mc & shape'). subst m.
  destruct (normal_derivation_neutral_case_empty_inv wfΣ declared irrelevant left)
    as (ci0 & p0 & c0 & md0 & id0 & nI0 & node0 & _ & _ & _ & _ & _ &
      declared0 & _ & _ & _ & side0 & branches0 & args0 & context0 & return0 & scrutinee0).
  destruct (normal_derivation_neutral_case_empty_inv wfΣ declared irrelevant right)
    as (ci1 & p1 & c1 & md1 & id1 & nI1 & node1 & _ & _ & _ & _ & _ &
      declared1 & _ & _ & _ & side1 & branches1 & args1 & context1 & return1 & scrutinee1).
  noconf node0. noconf node1.
  pose proof declared as decl. pose proof declared0 as decl0.
  pose proof declared1 as decl1.
  unshelve eapply declared_inductive_to_gen in decl, decl0, decl1; tea.
  destruct (declared_inductive_inj decl decl0) as [<- <-].
  destruct (declared_inductive_inj decl decl1) as [<- <-].
  cbn [predicate_with_return] in args1, context1, return1, scrutinee1.
  pose (typeUnique := fun Γ A n m s s'
    (l : deep_type Σ Γ A n s) (r : deep_type Σ Γ A m s') =>
    (deep_type_unique wfΣ hNorm hInj l r).1).
  pose (termUnique := fun Γ t A n m nA mA s s'
    (l : deep_normal Σ Γ t n A nA s) (r : deep_normal Σ Γ t m A mA s') =>
    (deep_normal_unique wfΣ hNorm hInj l r).1).
  pose proof (args_unique_of_term_unique termUnique _ _ _ _ _ args0 args1) as ep.
  pose proof (context_unique_of_type_term_unique typeUnique termUnique
    _ _ _ _ context0 context1) as ectx.
  pose proof (compareReturn _ _ _ return0 return1) as eret.
  assert (ec : normal_form_eqb Σ nc mc = true).
  { eapply (complete_proof_case wfΣ hNorm hInj);
      [| |exact scrutinee0|exact scrutinee1]. all: reflexivity. }
  cbn [normal_form_eqb predicate_with_return].
  now rw !eqb_refl !normal_sort_eqb_refl
    (normal_form_eqb_refl _ (normal_instance p.(puinst))) ep ectx eret ec.
Qed.

Theorem neutral_case_empty_structural_return_comparison
    {Γ ci p r' c c' np nctx nret nc m A B s s' md id R} :
  declared_inductive Σ ci.(ci_ind) md id ->
  id.(ind_ctors) = [] -> id.(ind_relevance) = Irrelevant ->
  structural_type_form nret ->
  cumulSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
    Conv p.(preturn) r' (tSort R) ->
  deep_neutral Σ Γ (tCase ci p c [])
    (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
      (normal_instance p.(puinst)) np nctx nret nfNil nc nfNil) A s ->
  deep_neutral Σ Γ (tCase ci (predicate_with_return p r') c' []) m B s' ->
  normal_form_eqb Σ
    (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
      (normal_instance p.(puinst)) np nctx nret nfNil nc nfNil) m = true.
Proof.
  intros declared empty irrelevant shape converted left right.
  eapply neutral_case_empty_return_comparison; try eassumption.
  intros mret S S' returnLeft returnRight.
  exact (structural_type_comparison_complete wfΣ hInj _ shape
    _ _ _ _ _ _ _ _
    (normal_ctx_bridge_refl (typing_wf_local
      (deep_type_has_type Σ _ _ _ _ returnLeft))) returnLeft returnRight converted).
Qed.

Theorem neutral_case_empty_neutral_return_comparison
    (injective : DeclarativeNeutralInjectivity Σ)
    {Γ ci p r' c c' np nctx nret nc m A B s s' md id R} :
  declared_inductive Σ ci.(ci_ind) md id ->
  id.(ind_ctors) = [] -> id.(ind_relevance) = Irrelevant ->
  structural_neutral_form nret ->
  cumulSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
    Conv p.(preturn) r' (tSort R) ->
  deep_neutral Σ Γ (tCase ci p c [])
    (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
      (normal_instance p.(puinst)) np nctx nret nfNil nc nfNil) A s ->
  deep_neutral Σ Γ (tCase ci (predicate_with_return p r') c' []) m B s' ->
  normal_form_eqb Σ
    (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
      (normal_instance p.(puinst)) np nctx nret nfNil nc nfNil) m = true.
Proof.
  intros declared empty irrelevant shape converted left right.
  eapply neutral_case_empty_return_comparison; try eassumption.
  intros mret S S' returnLeft returnRight.
  exact (structural_neutral_type_comparison_complete wfΣ hNorm hInj injective
    shape returnLeft returnRight converted).
Qed.

(** Declarative neutral injectivity supplies return conversion. The typing
    side condition identifies the stored telescope with the declared one. *)
Lemma neutral_case_empty_declarative_return_conversion
    (injective : DeclarativeNeutralInjectivity Σ)
    {Γ ci p r' c c' np nctx nret nc m A B s s' R md id} :
  declared_inductive Σ ci.(ci_ind) md id ->
  id.(ind_relevance) = Irrelevant ->
  deep_neutral Σ Γ (tCase ci p c [])
    (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
      (normal_instance p.(puinst)) np nctx nret nfNil nc nfNil) A s ->
  deep_neutral Σ Γ (tCase ci (predicate_with_return p r') c' []) m B s' ->
  cumulSpec0 typing Σ Γ Conv (tCase ci p c [])
    (tCase ci (predicate_with_return p r') c' []) (tSort R) ->
  cumulSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
    Conv p.(preturn) r' (tSort p.(psort)).
Proof.
  intros declared irrelevant left right converted.
  pose proof (injective Γ _ _ _ (dpt_sort Σ Γ R)
    (normal_derivation_neutral_whne wfΣ left)
    (normal_derivation_neutral_whne wfΣ right) converted) as agreement.
  destruct (declarative_neutral_case_left agreement)
    as (p1 & c1 & brs1 & typs & indices & md1 & id1 & node & _ & _ & predicateConv & _).
  noconf node.
  pose proof predicateConv.2.2.2 as returnConv.
  cbn [predicate_with_return] in returnConv.
  destruct (normal_derivation_neutral_case_empty_inv wfΣ declared irrelevant left)
    as (ci0 & p0 & c0 & md0 & id0 & nI0 & node0 & _ & _ & _ & _ & _ &
      declared0 & _ & _ & _ & side0 & _).
  noconf node0.
  pose proof declared as decl. pose proof declared0 as decl0.
  unshelve eapply declared_inductive_to_gen in decl, decl0; tea.
  destruct (declared_inductive_inj decl decl0) as [<- <-].
  destruct side0 as [_ _ _ _ contextEq _ _ _ _ _ _ _].
  rw -(case_predicate_context_eq contextEq) in returnConv.
  exact returnConv.
Qed.

(** A type-valued empty case is already a weak-head neutral. Its normal
    certificate therefore exposes a neutral certificate for the same form. *)
Lemma deep_normal_empty_case_neutral
    {Γ ci p c n A nA s R md id} :
  declared_inductive Σ ci.(ci_ind) md id ->
  id.(ind_ctors) = [] -> id.(ind_relevance) = Irrelevant ->
  typing Σ Γ (tCase ci p c []) (tSort R) ->
  deep_normal Σ Γ (tCase ci p c []) n A nA s ->
  ∑ T S, deep_neutral Σ Γ (tCase ci p c []) n T S.
Proof.
  intros declared empty irrelevant sorted normal.
  destruct (deep_normal_typed_at_sort wfΣ hNorm hInj normal sorted)
    as [R' typeCert].
  eapply (deep_type_whne_certificate wfΣ hNorm hInj); [|exact typeCert].
  eapply dn_whne_case_empty; [exact declared|exact irrelevant|exact empty|reflexivity|].
  exact (typing_case_scrutinee (deep_normal_soundness Σ _ _ _ _ _ _ normal)).
Qed.

Theorem deep_normal_empty_case_proof_scrutinees_comparison
    {Γ ci p c c' n m A B nA nB s s' R R' md id} :
  declared_inductive Σ ci.(ci_ind) md id ->
  id.(ind_ctors) = [] -> id.(ind_relevance) = Irrelevant ->
  typing Σ Γ (tCase ci p c []) (tSort R) ->
  typing Σ Γ (tCase ci p c' []) (tSort R') ->
  deep_normal Σ Γ (tCase ci p c []) n A nA s ->
  deep_normal Σ Γ (tCase ci p c' []) m B nB s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros declared empty irrelevant sorted sorted' left right.
  destruct (deep_normal_empty_case_neutral declared empty irrelevant sorted left)
    as [T [S neutralLeft]].
  destruct (deep_normal_empty_case_neutral declared empty irrelevant sorted' right)
    as [T' [S' neutralRight]].
  exact (neutral_case_empty_proof_scrutinees_comparison
    declared empty irrelevant neutralLeft neutralRight).
Qed.

End CaseComparison.
