(* Distributed under the terms of the MIT license. *)

(** Completeness of the comparison of normal forms, from the closure lemma
    (section 3.3 of [COMPLETENESS_PLAN.md]). The cases are proved one by one
    here, and assembled by induction on the declarative derivation once they
    are all available. The computation rules are weak-head steps, which
    normalization is deterministic under; the congruences of the formers go
    through related closures ([complete_app] of PCUICNormalDeep.v); the
    congruences of binders compare the two bodies in the two extended
    contexts, which the closure lemma relates. *)

From Stdlib Require Import ssreflect ssrbool.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICSigmaCalculus PCUICInstDef PCUICTyping PCUICCumulativitySpec
  PCUICInstTyp PCUICConvStatements PCUICCumulTypingCore PCUICTypeJoin
  PCUICSubstitution.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormal
  PCUICNormalFormEquality PCUICNormalReduction PCUICNormalDet PCUICNormalSound
  PCUICNormalTransport PCUICNormalSource PCUICNormalClosure PCUICNormalEta
  PCUICNormalUnivDet PCUICAlgoConvSound PCUICNormalInjectivity PCUICNormalComplete
  PCUICNormalSim PCUICNormalSimTyping
  PCUICNormalSimTerm PCUICNormalHeadRel PCUICNormalDeep.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Completeness.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context {norm : DeepNormalizationIn Σ}.
Context (hInj : DeepTypeCtorInjStatement Σ).
Context (gaps : CumulTypingStatement Σ).
Context (htel : ind_telescope_let_free Σ).
Context (hHead : HeadSound Σ).

(** Reflexivity: normalization is deterministic. *)
Theorem complete_refl {Γ t A n n' nA nA' s s'} :
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Γ t n' A nA' s' ->
  normal_form_eqb Σ n n' = true.
Proof using wfΣ. intros h h'. exact (deep_normal_unique h h').1. Qed.

(** The computation rules: a term and its weak-head reduct have the same
    normal form, whatever the step was. *)
Theorem complete_whred {Γ t u A n n' nA nA' s s'} :
  whred Σ Γ t u -> deep_normal Σ Γ t n A nA s -> deep_normal Σ Γ u n' A nA' s' ->
  normal_form_eqb Σ n n' = true.
Proof using wfΣ norm gaps hHead.
  intros r h h'.
  pose proof (hu := whred_typing gaps hHead (deep_normal_typing _ _ _ _ _ _ h).2 r).
  exact (complete_refl (deep_normal_reduct gaps hu r h) h').
Qed.

Theorem complete_whred1 {Γ t u A n n' nA nA' s s'} :
  whred1 Σ Γ t u -> deep_normal Σ Γ t n A nA s -> deep_normal Σ Γ u n' A nA' s' ->
  normal_form_eqb Σ n n' = true.
Proof using wfΣ norm gaps hHead. intro st. exact (complete_whred (whred1_whred st)). Qed.

(** Types: the product congruence. The normal form of a product is read off
    the normal forms of its domain and codomain, so no closure is needed. *)
Theorem complete_prod {Γ na na' A A' B B' n n' nA nA' nB nB' s s' sA sA' sB sB'} :
  na.(binder_relevance) = na'.(binder_relevance) ->
  deep_type Σ Γ A nA sA -> deep_type Σ Γ A' nA' sA' -> normal_form_eqb Σ nA nA' = true ->
  deep_type Σ (Γ ,, vass na A) B nB sB -> deep_type Σ (Γ ,, vass na' A') B' nB' sB' ->
  normal_form_eqb Σ nB nB' = true ->
  deep_type Σ Γ (tProd na A B) n s -> deep_type Σ Γ (tProd na' A' B') n' s' ->
  normal_form_eqb Σ n n' = true.
Proof using wfΣ.
  intros er hA hA' eA hB hB' eB D D'.
  destruct (deep_type_prod_inv D) as (nA0 & nB0 & sA0 & sB0 & -> & _ & hA0 & hB0).
  destruct (deep_type_prod_inv D') as (nA0' & nB0' & sA0' & sB0' & -> & _ & hA0' & hB0').
  cbn [normal_form_eqb]. rw er eqb_refl /=.
  pose proof (e1 := (deep_type_unique hA0 hA).1).
  pose proof (e2 := (deep_type_unique hA' hA0').1).
  pose proof (e3 := (deep_type_unique hB0 hB).1).
  pose proof (e4 := (deep_type_unique hB' hB0').1).
  rw (normal_form_eqb_trans _ _ _ _ e1 (normal_form_eqb_trans _ _ _ _ eA e2)).
  exact (normal_form_eqb_trans _ _ _ _ e3 (normal_form_eqb_trans _ _ _ _ eB e4)).
Qed.

(** The eta rule is the only one for a weak-head normal term at a product
    type: the normal form is the eta-long one. *)
Lemma deep_normal_fun_inv {Γ f n T nT s na A B} :
  deep_normal Σ Γ f n T nT s -> Sort.is_prop s = false -> whnf Σ Γ f ->
  whred Σ Γ T (tProd na A B) ->
  ∑ nA nB nb s1 s2, (n = nfLambda na.(binder_relevance) nA nB nb) ×
    deep_type Σ Γ A nA s1 × deep_type Σ (Γ ,, vass na A) B nB s2 ×
    deep_normal Σ (Γ ,, vass na A) (tApp (lift0 1 f) (tRel 0)) nb B nB s2.
Proof using wfΣ.
  intros h p hw r. unfold deep_normal in h. inversion h; subst; [discriminate p|].
  match goal with H : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => inversion H; subst end.
  match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
  match goal with r0 : normal_derivation _ (nj_red _ f ?t), vt : normal_derivation _ (nj_whnf _ ?t) |- _ =>
    pose proof (deep_whnf_unique_det r0 vt (whred_refl (Σ := Σ)) hw) as ee; subst t end.
  match goal with rT : normal_derivation _ (nj_red _ T ?T1), vT : normal_derivation _ (nj_whnf _ ?T1) |- _ =>
    pose proof (deep_whnf_unique_det rT vT r (dn_whnf_prod Σ Γ na A B)) as ee; subst T1 end.
  match goal with H : normal_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ => inversion H; subst end.
  all: try solve [exfalso; solve_discr].
  all: first
    [ solve [eexists _, _, _, _, _; split; [reflexivity|]; split; [eassumption|]; split; eassumption]
    | solve [exfalso; cbn in *; contradiction]
    | solve [exfalso; match goal with H : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
        exact (deep_whne_not_product _ _ _ _ _ (normal_derivation_neutral_whne H)) end] ].
Qed.

(** The eta-long body of an abstraction reduces to its body. *)
Lemma eta_body_beta {Γ na A b} :
  whred1 Σ Γ (tApp (lift0 1 (tLambda na A b)) (tRel 0)) b.
Proof using Type.
  cbn. pose proof (dn_beta Σ Γ na (lift0 1 A) (lift 1 1 b) (tRel 0)) as h.
  rw PCUICConvCheckProps.subst_rel0_lift_id in h. exact h.
Qed.

(** Terms at product types: the normal form is determined by the normal
    forms of the domain, of the codomain and of the eta-long body. This is
    the binder congruence: the two bodies are compared in the two extended
    contexts. *)
Theorem complete_eta {Γ f f' na na' A A' B B' T T' n n' nT nT' s s'
    nA nA' nB nB' sA sA' sB sB' nb nb'} :
  whred Σ Γ T (tProd na A B) -> whred Σ Γ T' (tProd na' A' B') ->
  na.(binder_relevance) = na'.(binder_relevance) ->
  deep_type Σ Γ A nA sA -> deep_type Σ Γ A' nA' sA' -> normal_form_eqb Σ nA nA' = true ->
  deep_type Σ (Γ ,, vass na A) B nB sB -> deep_type Σ (Γ ,, vass na' A') B' nB' sB' ->
  normal_form_eqb Σ nB nB' = true ->
  deep_normal Σ (Γ ,, vass na A) (tApp (lift0 1 f) (tRel 0)) nb B nB sB ->
  deep_normal Σ (Γ ,, vass na' A') (tApp (lift0 1 f') (tRel 0)) nb' B' nB' sB' ->
  normal_form_eqb Σ nb nb' = true ->
  deep_normal Σ Γ f n T nT s -> deep_normal Σ Γ f' n' T' nT' s' ->
  Sort.is_prop s = false -> Sort.is_prop s' = false -> whnf Σ Γ f -> whnf Σ Γ f' ->
  normal_form_eqb Σ n n' = true.
Proof using wfΣ.
  intros rT rT' er hA hA' eA hB hB' eB hb hb' eb D D' p p' vf vf'.
  destruct (deep_normal_fun_inv D p vf rT) as (nA0 & nB0 & nb0 & sA0 & sB0 & -> & hA0 & hB0 & hb0).
  destruct (deep_normal_fun_inv D' p' vf' rT')
    as (nA0' & nB0' & nb0' & sA0' & sB0' & -> & hA0' & hB0' & hb0').
  cbn [normal_form_eqb]. rw er eqb_refl /=.
  pose proof (e1 := (deep_type_unique hA0 hA).1).
  pose proof (e2 := (deep_type_unique hA' hA0').1).
  pose proof (e3 := (deep_type_unique hB0 hB).1).
  pose proof (e4 := (deep_type_unique hB' hB0').1).
  pose proof (e5 := (deep_normal_unique hb0 hb).1).
  pose proof (e6 := (deep_normal_unique hb' hb0').1).
  rw (normal_form_eqb_trans _ _ _ _ e1 (normal_form_eqb_trans _ _ _ _ eA e2)).
  rw (normal_form_eqb_trans _ _ _ _ e3 (normal_form_eqb_trans _ _ _ _ eB e4)).
  exact (normal_form_eqb_trans _ _ _ _ e5 (normal_form_eqb_trans _ _ _ _ eb e6)).
Qed.

End Completeness.
