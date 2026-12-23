(* Distributed under the terms of the MIT license. *)
(** Regression examples for computational normalization. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICEquality
  PCUICCumulativitySpec PCUICGlobalEnv PCUICEraseAnnotations.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Importing the computational relation does not load the concrete typing
    relation, nor its old typing-certified soundness theorem. *)
Fail Check typing.
Fail Check deep_normal_soundness.

Section ConvertedApplication.
Context {cf : checker_flags} {gc : PCUICGuard.GuardChecker} {Σ : global_env_ext}.
Definition test_na : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition test_U := Sort.super sSProp.
Definition test_PS := Sort.sort_of_product test_U test_U.
Context (hSProp : wf_sort Σ sSProp).
Context (hU : wf_sort Σ test_U) (hPS : wf_sort Σ test_PS).

Definition test_Z := tLetIn test_na (Sort.super test_U)
  (tSort sSProp) (tSort test_U) (tSort sSProp) (tSort test_U).
Definition test_P := tProd test_na test_U test_U (tSort sSProp) test_Z.
Definition test_Γ := [vass test_na test_U (tSort sSProp);
                     vass test_na test_PS test_P].
Definition test_nP := nfProd Relevant test_U test_U (nfSort sSProp) (nfSort sSProp).
Definition test_app := tApp test_na test_U test_U
  (tSort sSProp) (tSort sSProp) (tRel 1) (tRel 0).
Definition test_napp := nfApp Relevant test_U test_U
  (nfRel 1) (nfSort sSProp) (nfSort sSProp) (nfRel 0).

Lemma test_domain_whnf Γ :
  deep_type_whnf Σ Γ (tSort sSProp) (nfSort sSProp) test_U.
Proof.
  apply dn_type_sort; [exact hSProp|exact hU|apply normal_sort_eqb_refl].
Qed.

Lemma test_domain Γ : deep_type Σ Γ (tSort sSProp) (nfSort sSProp) test_U.
Proof.
  eapply dn_type_red; [|apply test_domain_whnf].
  apply dn_red_type; [apply dn_red_refl|apply dn_whnf_sort].
Qed.

Lemma test_codomain Γ : deep_type Σ Γ test_Z (nfSort sSProp) test_U.
Proof.
  eapply dn_type_red; [|apply test_domain_whnf].
  apply dn_red_type; [|apply dn_whnf_sort].
  eapply dn_red_step; [apply dn_zeta|apply dn_red_refl].
Qed.

Lemma test_inferred_type Γ : deep_type Σ Γ test_P test_nP test_PS.
Proof.
  eapply dn_type_red.
  - apply dn_red_type; [apply dn_red_refl|apply dn_whnf_prod].
  - change test_nP with (nf_prod test_na.(binder_relevance) test_U test_U
      (nfSort sSProp) (nfSort sSProp)).
    apply dn_type_prod.
    + exact hPS.
    + reflexivity.
    + apply normal_sort_eqb_refl.
    + apply test_domain.
    + apply test_codomain.
Qed.

Lemma test_head : deep_neutral Σ test_Γ (tRel 1) (nfRel 1) test_P test_PS.
Proof.
  eapply dn_neutral_rel with (decl := vass test_na test_PS test_P).
  - reflexivity.
  - apply normal_sort_eqb_refl.
  - apply dn_whne_rel. reflexivity.
  - apply test_inferred_type.
Qed.

Lemma test_argument :
  deep_normal Σ test_Γ (tRel 0) (nfRel 0) (tSort sSProp) (nfSort sSProp) test_U.
Proof.
  eapply dn_normal_red.
  - apply dn_red_type; [apply dn_red_refl|apply dn_whnf_sort].
  - apply dn_red_term; [apply dn_red_refl|].
    apply dn_whnf_ne. apply dn_whne_rel. reflexivity.
  - eapply dn_normal_neutral.
    + reflexivity.
    + apply test_domain_whnf.
    + exact I.
    + intros i u args mdecl idecl e. discriminate e.
    + eapply dn_neutral_rel with (decl := vass test_na test_U (tSort sSProp)).
      * reflexivity.
      * apply normal_sort_eqb_refl.
      * apply dn_whne_rel. reflexivity.
      * apply test_domain.
    + apply test_domain.
    + apply normal_type_el_eqb_refl.
  - reflexivity.
Qed.

(** The head's declared codomain contains a let while the application's
    stored codomain is [SProp]. Their normalized products compare equal, and
    the result type is the declared codomain, read off the head's type.
    This was the original obstruction to global normalization. *)
Lemma converted_application_neutral :
  deep_neutral Σ test_Γ test_app test_napp test_Z test_U.
Proof.
  unfold test_app, test_napp. change test_Z with (test_Z {0 := tRel 0}).
  eapply dn_neutral_app with (S := test_PS) (nTf := test_nP).
  - apply dn_whne_app; [apply dn_whne_rel; reflexivity|reflexivity|reflexivity].
  - reflexivity.
  - reflexivity.
  (* the head's type IS a product, and its sort IS the product sort the
     application's two stored sorts build *)
  - exact hPS.
  - apply normal_sort_eqb_refl.
  - apply test_head.
  - apply test_inferred_type.
  - apply test_domain.
  - apply test_domain.
  - apply normal_form_eqb_refl.
  - apply test_argument.
  - apply test_argument.
Qed.

Lemma converted_application_normalizes :
  deep_normal Σ test_Γ test_app test_napp (tSort sSProp) (nfSort sSProp) test_U.
Proof.
  eapply dn_normal_red.
  - apply dn_red_type; [apply dn_red_refl|apply dn_whnf_sort].
  - apply dn_red_term; [apply dn_red_refl|].
    apply dn_whnf_ne. apply dn_whne_app;
      [apply dn_whne_rel; reflexivity|reflexivity|reflexivity].
  - eapply dn_normal_neutral.
    + reflexivity.
    + apply test_domain_whnf.
    + exact I.
    + intros i u args mdecl idecl e. discriminate e.
    + apply converted_application_neutral.
    + apply test_codomain.
    + apply normal_type_el_eqb_refl.
  - reflexivity.
Qed.

End ConvertedApplication.

(** Prop <= Type, outward rule: the two sides of [conv_prod_up_out] get the
    same form through [nf_prod], and a lift out of [Prop] over a node of a
    variance block stays a recorded lift ([nf_up]). *)
Section OutwardLift.
Context {cf : checker_flags} {gc : PCUICGuard.GuardChecker} {Σ : global_env_ext}.
Definition o_na : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition o_U := Sort.super sProp.
Definition o_S1 := Sort.sort_of_product o_U o_U.
Definition o_S2 := Sort.sort_of_product o_U o_S1.
Context (hP : wf_sort Σ sProp) (hU : wf_sort Σ o_U)
  (hS1 : wf_sort Σ o_S1) (hS2 : wf_sort Σ o_S2).
Context (hle : leq_sort (global_ext_constraints Σ) sProp o_U)
  (hle1 : leq_sort (global_ext_constraints Σ) sProp o_S1)
  (hle2 : leq_sort (global_ext_constraints Σ) sProp o_S2).

Definition o_A := tSort sProp.
Definition o_nA := nfSort sProp.
Definition o_bind := vass o_na o_U o_A.

Lemma o_neq s : Sort.is_propositional s = false ->
  normal_sort_eqb Σ sProp s = false.
Proof.
  intro h. destruct (normal_sort_eqb Σ sProp s) eqn:e; [|reflexivity].
  apply PCUICNormalForms.normal_sort_eqb_spec in e.
  destruct s; cbn in e, h; try contradiction; discriminate h.
Qed.

Lemma o_A_whnf Γ : deep_type_whnf Σ Γ o_A o_nA o_U.
Proof.
  apply dn_type_sort; [exact hP|exact hU|apply normal_sort_eqb_refl].
Qed.

Lemma o_A_type Γ : deep_type Σ Γ o_A o_nA o_U.
Proof.
  eapply dn_type_red; [|apply o_A_whnf].
  apply dn_red_type; [apply dn_red_refl|apply dn_whnf_sort].
Qed.

(** The proposition [Q] is the variable bound by the product. *)
Lemma o_Q_whnf Γ : deep_type_whnf Σ (Γ ,, o_bind) (tRel 0) (nfRel 0) sProp.
Proof.
  eapply dn_type_neutral with (A' := lift0 1 o_A) (S := o_U).
  - exact hP.
  - apply o_A_type.
  - apply dn_whne_rel. reflexivity.
  - eapply dn_neutral_rel with (decl := o_bind).
    + reflexivity.
    + apply normal_sort_eqb_refl.
    + apply dn_whne_rel. reflexivity.
    + apply o_A_type.
  - apply normal_type_el_eqb_refl.
Qed.

Lemma o_Q Γ : deep_type Σ (Γ ,, o_bind) (tRel 0) (nfRel 0) sProp.
Proof.
  eapply dn_type_red; [|apply o_Q_whnf].
  apply dn_red_type; [apply dn_red_refl|].
  apply dn_whnf_ne. apply dn_whne_rel. reflexivity.
Qed.

Lemma o_upQ_whnf Γ :
  deep_type_whnf Σ (Γ ,, o_bind) (tUp sProp o_U (tRel 0))
    (nfUp sProp o_U (nfRel 0)) o_U.
Proof.
  change (nfUp sProp o_U (nfRel 0)) with (nf_up sProp o_U (nfRel 0)).
  apply dn_type_up; try assumption.
  - apply normal_sort_eqb_refl.
  - now apply o_neq.
  - apply o_Q_whnf.
Qed.

Lemma o_upQ Γ :
  deep_type Σ (Γ ,, o_bind) (tUp sProp o_U (tRel 0))
    (nfUp sProp o_U (nfRel 0)) o_U.
Proof.
  eapply dn_type_red; [|apply o_upQ_whnf].
  apply dn_red_type; [apply dn_red_refl|].
  apply dn_whnf_up_ne; [now apply o_neq|].
  apply dn_whne_rel. reflexivity.
Qed.

(** [t = Pi A (tUp p S Q)] and [u = tUp p S1 (Pi A Q)] have the same form. *)
Definition o_t := tProd o_na o_U o_U o_A (tUp sProp o_U (tRel 0)).
Definition o_u := tUp sProp o_S1 (tProd o_na o_U sProp o_A (tRel 0)).
Definition o_form :=
  nfUp sProp o_S1 (nfProd Relevant o_U sProp o_nA (nfRel 0)).

Lemma o_t_whnf Γ : deep_type_whnf Σ Γ o_t o_form o_S1.
Proof.
  change o_form with
    (nf_prod o_na.(binder_relevance) o_U o_U o_nA (nfUp sProp o_U (nfRel 0))).
  apply dn_type_prod.
  - exact hS1.
  - reflexivity.
  - apply normal_sort_eqb_refl.
  - apply o_A_type.
  - apply o_upQ.
Qed.

Lemma o_t_type Γ : deep_type Σ Γ o_t o_form o_S1.
Proof.
  eapply dn_type_red; [|apply o_t_whnf].
  apply dn_red_type; [apply dn_red_refl|apply dn_whnf_prod].
Qed.

Lemma o_prodQ_whnf Γ :
  deep_type_whnf Σ Γ (tProd o_na o_U sProp o_A (tRel 0))
    (nfProd Relevant o_U sProp o_nA (nfRel 0)) sProp.
Proof.
  change (nfProd Relevant o_U sProp o_nA (nfRel 0)) with
    (nf_prod o_na.(binder_relevance) o_U sProp o_nA (nfRel 0)).
  apply dn_type_prod.
  - exact hP.
  - reflexivity.
  - apply normal_sort_eqb_refl.
  - apply o_A_type.
  - apply o_Q.
Qed.

Lemma o_u_whnf Γ : deep_type_whnf Σ Γ o_u o_form o_S1.
Proof.
  change o_form with
    (nf_up sProp o_S1 (nfProd Relevant o_U sProp o_nA (nfRel 0))).
  apply dn_type_up; try assumption.
  - apply normal_sort_eqb_refl.
  - now apply o_neq.
  - apply o_prodQ_whnf.
Qed.

Lemma o_u_type Γ : deep_type Σ Γ o_u o_form o_S1.
Proof.
  eapply dn_type_red; [|apply o_u_whnf].
  apply dn_red_type; [apply dn_red_refl|].
  apply dn_whnf_up_prod; [now apply o_neq|discriminate].
Qed.

(** The nested pair [Pi A0. Pi A1. tUp p S Q] and
    [tUp p S2 (Pi A0. Pi A1. Q)]: the lift is recorded at the outer root. *)
Definition o_t2 := tProd o_na o_U o_S1 o_A o_t.
Definition o_u2 :=
  tUp sProp o_S2
    (tProd o_na o_U sProp o_A (tProd o_na o_U sProp o_A (tRel 0))).
Definition o_form2 :=
  nfUp sProp o_S2
    (nfProd Relevant o_U sProp o_nA
       (nfProd Relevant o_U sProp o_nA (nfRel 0))).

Lemma o_t2_type Γ : deep_type Σ Γ o_t2 o_form2 o_S2.
Proof.
  eapply dn_type_red.
  - apply dn_red_type; [apply dn_red_refl|apply dn_whnf_prod].
  - change o_form2 with
      (nf_prod o_na.(binder_relevance) o_U o_S1 o_nA o_form).
    apply dn_type_prod.
    + exact hS2.
    + reflexivity.
    + apply normal_sort_eqb_refl.
    + apply o_A_type.
    + apply o_t_type.
Qed.

Lemma o_prodQ_type Γ :
  deep_type Σ Γ (tProd o_na o_U sProp o_A (tRel 0))
    (nfProd Relevant o_U sProp o_nA (nfRel 0)) sProp.
Proof.
  eapply dn_type_red; [|apply o_prodQ_whnf].
  apply dn_red_type; [apply dn_red_refl|apply dn_whnf_prod].
Qed.

Lemma o_u2_type Γ : deep_type Σ Γ o_u2 o_form2 o_S2.
Proof.
  eapply dn_type_red.
  - apply dn_red_type; [apply dn_red_refl|].
    apply dn_whnf_up_prod; [now apply o_neq|discriminate].
  - change o_form2 with
      (nf_up sProp o_S2
         (nfProd Relevant o_U sProp o_nA
            (nfProd Relevant o_U sProp o_nA (nfRel 0)))).
    apply dn_type_up; try assumption.
    + apply normal_sort_eqb_refl.
    + now apply o_neq.
    + change (nfProd Relevant o_U sProp o_nA
               (nfProd Relevant o_U sProp o_nA (nfRel 0))) with
        (nf_prod o_na.(binder_relevance) o_U sProp o_nA
           (nfProd Relevant o_U sProp o_nA (nfRel 0))).
      apply dn_type_prod.
      * exact hP.
      * reflexivity.
      * apply normal_sort_eqb_refl.
      * apply o_A_type.
      * apply o_prodQ_type.
Qed.

(** The redex variant: the codomain is a beta redex that reduces to the
    lift; the form is the one of [o_t]. *)
Definition o_redex :=
  tApp o_na o_U o_U (tSort o_U) (tSort o_U)
    (tLambda o_na o_U o_U (tSort o_U) (tSort o_U) (tRel 0))
    (tUp sProp o_U (tRel 0)).
Definition o_tr := tProd o_na o_U o_U o_A o_redex.

Lemma o_tr_type Γ : deep_type Σ Γ o_tr o_form o_S1.
Proof.
  eapply dn_type_red.
  - apply dn_red_type; [apply dn_red_refl|apply dn_whnf_prod].
  - change o_form with
      (nf_prod o_na.(binder_relevance) o_U o_U o_nA (nfUp sProp o_U (nfRel 0))).
    apply dn_type_prod.
    + exact hS1.
    + reflexivity.
    + apply normal_sort_eqb_refl.
    + apply o_A_type.
    + eapply dn_type_red; [|apply o_upQ_whnf].
      apply dn_red_type.
      * eapply dn_red_step; [apply dn_beta|]. apply dn_red_refl.
      * apply dn_whnf_up_ne; [now apply o_neq|].
        apply dn_whne_rel. reflexivity.
Qed.

(** A lifted [Prop] block: a node of a variance block at [Prop], lifted to a
    type sort.  The lift changes the kind, so [nf_up] records it, and the two
    sides of the outward rule again get one form. *)
Context (i : inductive) (u : Instance.t) (mdecl : mutual_inductive_body)
  (idecl : one_inductive_body) (v : list Variance.t).
Context (hdecl : declared_inductive Σ i mdecl idecl)
  (hvar : ind_var i mdecl idecl = Some v)
  (hcons : consistent_instance_ext Σ mdecl.(ind_universes) u)
  (htel : ind_telescope mdecl idecl u = [])
  (hsort : idecl.(ind_sort)@[u] = sProp).

Definition o_nI :=
  nfIndV i idecl.(ind_sort)@[u] (masked_instance v u)
    (el_args u (ind_declared_telescope mdecl idecl) nfNil).

Lemma o_I_whnf Γ : deep_type_whnf Σ Γ (tInd i u []) o_nI sProp.
Proof.
  eapply dn_type_indV; try eassumption.
  - rewrite hsort. apply normal_sort_eqb_refl.
  - rewrite htel. apply dn_args_nil.
Qed.

Lemma o_I_type Γ : deep_type Σ Γ (tInd i u []) o_nI sProp.
Proof.
  eapply dn_type_red; [|apply o_I_whnf].
  apply dn_red_type; [apply dn_red_refl|apply dn_whnf_ind].
Qed.

(** The lift of the block keeps its lift. *)
Lemma o_upI_form : nf_up sProp o_U o_nI = nfUp sProp o_U o_nI.
Proof. reflexivity. Qed.

Lemma o_upI_type Γ :
  deep_type Σ Γ (tUp sProp o_U (tInd i u [])) (nfUp sProp o_U o_nI) o_U.
Proof.
  eapply dn_type_red.
  - apply dn_red_type; [apply dn_red_refl|].
    apply dn_whnf_up_ind. now apply o_neq.
  - rewrite <- o_upI_form.
    apply dn_type_up; try assumption.
    + apply normal_sort_eqb_refl.
    + now apply o_neq.
    + apply o_I_whnf.
Qed.

Definition o_tI := tProd o_na o_U o_U o_A (tUp sProp o_U (tInd i u [])).
Definition o_uI := tUp sProp o_S1 (tProd o_na o_U sProp o_A (tInd i u [])).
Definition o_formI :=
  nfUp sProp o_S1 (nfProd Relevant o_U sProp o_nA o_nI).

Lemma o_tI_type Γ : deep_type Σ Γ o_tI o_formI o_S1.
Proof.
  eapply dn_type_red.
  - apply dn_red_type; [apply dn_red_refl|apply dn_whnf_prod].
  - change o_formI with
      (nf_prod o_na.(binder_relevance) o_U o_U o_nA (nfUp sProp o_U o_nI)).
    apply dn_type_prod.
    + exact hS1.
    + reflexivity.
    + apply normal_sort_eqb_refl.
    + apply o_A_type.
    + apply o_upI_type.
Qed.

Lemma o_uI_type Γ : deep_type Σ Γ o_uI o_formI o_S1.
Proof.
  eapply dn_type_red.
  - apply dn_red_type; [apply dn_red_refl|].
    apply dn_whnf_up_prod; [now apply o_neq|discriminate].
  - change o_formI with
      (nf_up sProp o_S1 (nfProd Relevant o_U sProp o_nA o_nI)).
    apply dn_type_up; try assumption.
    + apply normal_sort_eqb_refl.
    + now apply o_neq.
    + change (nfProd Relevant o_U sProp o_nA o_nI) with
        (nf_prod o_na.(binder_relevance) o_U sProp o_nA o_nI).
      apply dn_type_prod.
      * exact hP.
      * reflexivity.
      * apply normal_sort_eqb_refl.
      * apply o_A_type.
      * apply o_I_type.
Qed.

(** Term level pair (ninth session, step 3a).  One function [fun x => b],
    read at [Pi A (tUp p S Q)] and at [tUp p S1 (Pi A Q)].  The body is
    abstract: its certificate at [Q] is a hypothesis, shared by the two
    readings. *)
Context (Γ0 : context) (o_b : term) (o_nb : normal_form).
Definition o_body := (lift 1 1 o_b) {0 := tRel 0}.
Context (hbw : normal_derivation Σ (nj_whnf (Γ0 ,, o_bind) o_body))
  (hb : deep_normal_whnf Σ (Γ0 ,, o_bind) o_body o_nb (tRel 0) (nfRel 0) sProp).

Definition o_f := tLambda o_na o_U o_U o_A (tUp sProp o_U (tRel 0)) o_b.
Definition o_lam_t := nfLambda Relevant o_U o_U o_nA (nfUp sProp o_U (nfRel 0)) o_nb.
Definition o_lam_u := nfLambda Relevant o_U sProp o_nA (nfRel 0) o_nb.

Lemma o_f_at_t : deep_normal_whnf Σ Γ0 o_f o_lam_t o_t o_form o_S1.
Proof.
  unfold deep_normal_whnf.
  change (nj_normal_whnf Γ0 o_f o_lam_t o_t o_form o_S1) with
    (nj_normal_whnf Γ0 o_f
      (nfLambda o_na.(binder_relevance) o_U o_U o_nA (nfUp sProp o_U (nfRel 0)) o_nb)
      (tProd o_na o_U o_U o_A (tUp sProp o_U (tRel 0)))
      (nf_prod o_na.(binder_relevance) o_U o_U o_nA (nfUp sProp o_U (nfRel 0))) o_S1).
  apply dn_normal_fun.
  - apply dn_whnf_lambda.
  - exact hS1.
  - reflexivity.
  - apply normal_sort_eqb_refl.
  - apply o_A_type.
  - apply o_upQ.
  - eapply dn_normal_red with (A' := tUp sProp o_U (tRel 0)) (t' := o_body).
    + apply dn_red_type; [apply dn_red_refl|].
      apply dn_whnf_up_ne; [now apply o_neq|].
      apply dn_whne_rel. reflexivity.
    + apply dn_red_term; [|exact hbw].
      eapply dn_red_step; [apply dn_beta|apply dn_red_refl].
    + change (nfUp sProp o_U (nfRel 0)) with (nf_up sProp o_U (nfRel 0)).
      apply dn_normal_at_up; try assumption.
      * apply normal_sort_eqb_refl.
      * now apply o_neq.
      * apply dn_whnf_up_ne; [now apply o_neq|].
        apply dn_whne_rel. reflexivity.
    + reflexivity.
Qed.

Lemma o_f_at_u : deep_normal_whnf Σ Γ0 o_f o_lam_u o_u o_form o_S1.
Proof.
  change o_form with
    (nf_up sProp o_S1 (nfProd Relevant o_U sProp o_nA (nfRel 0))).
  apply dn_normal_at_up; try assumption.
  - apply normal_sort_eqb_refl.
  - now apply o_neq.
  - apply dn_whnf_up_prod; [now apply o_neq|discriminate].
  - change (nj_normal_whnf Γ0 o_f o_lam_u
        (tProd o_na o_U sProp o_A (tRel 0))
        (nfProd Relevant o_U sProp o_nA (nfRel 0)) sProp) with
      (nj_normal_whnf Γ0 o_f
        (nfLambda o_na.(binder_relevance) o_U sProp o_nA (nfRel 0) o_nb)
        (tProd o_na o_U sProp o_A (tRel 0))
        (nf_prod o_na.(binder_relevance) o_U sProp o_nA (nfRel 0)) sProp).
    apply dn_normal_fun.
    + apply dn_whnf_lambda.
    + exact hP.
    + reflexivity.
    + apply normal_sort_eqb_refl.
    + apply o_A_type.
    + apply o_Q.
    + eapply dn_normal_red with (A' := tRel 0) (t' := o_body).
      * apply dn_red_type; [apply dn_red_refl|].
        apply dn_whnf_ne. apply dn_whne_rel. reflexivity.
      * apply dn_red_term; [|exact hbw].
        eapply dn_red_step; [apply dn_beta|apply dn_red_refl].
      * exact hb.
      * reflexivity.
Qed.

(** The two term forms differ in the stored codomain only, and the strict
    comparison accepts them: the codomains are compared up to lifts and
    [sProp] is a relevant sort. *)
Lemma o_lam_eqb : normal_form_eqb Σ o_lam_t o_lam_u = true.
Proof.
  unfold o_lam_t, o_lam_u. cbn [normal_form_eqb el_gen].
  rw (PCUICNormalForms.normal_form_eqb_refl Σ o_nb).
  rw ?PCUICNormalForms.normal_sort_eqb_refl. reflexivity.
Qed.

(** Neutral pair (step 3a).  A variable [x] applied to a variable [y : Prop],
    with [x] declared at the lifted product [o_u] or at the product [o_t], and
    the application annotated by the propositional product or by the product
    with the lifted codomain: the four mixes, by [dn_neutral_app],
    [dn_neutral_app_lower], [dn_neutral_app_up] and [dn_neutral_app_low]. *)
Definition o_ctx (X : term) : context := Γ0 ,, vass o_na o_S1 X ,, o_bind.
Definition o_app_p := tApp o_na o_U sProp o_A (tRel 0) (tRel 1) (tRel 0).
Definition o_app_S :=
  tApp o_na o_U o_U o_A (tUp sProp o_U (tRel 0)) (tRel 1) (tRel 0).
Definition o_napp_p := nfApp Relevant o_U sProp (nfRel 1) o_nA (nfRel 0) (nfRel 0).
Definition o_napp_S :=
  nfApp Relevant o_U o_U (nfRel 1) o_nA (nfUp sProp o_U (nfRel 0)) (nfRel 0).

Lemma o_arg X : deep_normal Σ (o_ctx X) (tRel 0) (nfRel 0) o_A o_nA o_U.
Proof.
  eapply dn_normal_red with (A' := o_A) (t' := tRel 0).
  - apply dn_red_type; [apply dn_red_refl|apply dn_whnf_sort].
  - apply dn_red_term; [apply dn_red_refl|].
    apply dn_whnf_ne. apply dn_whne_rel. reflexivity.
  - eapply dn_normal_neutral with (A' := lift0 1 o_A) (s' := o_U).
    + reflexivity.
    + apply o_A_whnf.
    + exact I.
    + intros; discriminate.
    + eapply dn_neutral_rel with (decl := o_bind).
      * reflexivity.
      * apply normal_sort_eqb_refl.
      * apply dn_whne_rel. reflexivity.
      * apply o_A_type.
    + apply o_A_type.
    + apply normal_type_el_eqb_refl.
  - reflexivity.
Qed.

Lemma o_head_u : deep_neutral Σ (o_ctx o_u) (tRel 1) (nfRel 1) o_u o_S1.
Proof.
  eapply dn_neutral_rel with (decl := vass o_na o_S1 o_u) (i := 1).
  - reflexivity.
  - apply normal_sort_eqb_refl.
  - apply dn_whne_rel. reflexivity.
  - apply o_u_type.
Qed.

Lemma o_head_t : deep_neutral Σ (o_ctx o_t) (tRel 1) (nfRel 1) o_t o_S1.
Proof.
  eapply dn_neutral_rel with (decl := vass o_na o_S1 o_t) (i := 1).
  - reflexivity.
  - apply normal_sort_eqb_refl.
  - apply dn_whne_rel. reflexivity.
  - apply o_t_type.
Qed.

Lemma o_whne_app X na sA sB A B :
  normal_derivation Σ (nj_whne (o_ctx X) (tApp na sA sB A B (tRel 1) (tRel 0))).
Proof.
  apply dn_whne_app; [apply dn_whne_rel; reflexivity|reflexivity|reflexivity].
Qed.

(** Head at the lifted product, propositional annotation. *)
Lemma o_app_u_p :
  deep_neutral Σ (o_ctx o_u) o_app_p o_napp_p ((tRel 0) {0 := tRel 0}) sProp.
Proof.
  eapply (dn_neutral_app_lower Σ _ o_na o_U sProp o_A (tRel 0) (tRel 1) (tRel 0)
    o_S1 _ _ _ _ o_na o_U sProp sProp o_A (tRel 0)).
  - apply o_whne_app.
  - reflexivity.
  - reflexivity.
  - exact hS1.
  - apply normal_sort_eqb_refl.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - apply o_head_u.
  - apply o_prodQ_type.
  - apply o_A_type.
  - apply o_Q.
  - apply PCUICNormalForms.normal_form_eqb_refl.
  - apply o_arg.
  - apply o_arg.
Qed.

(** Head at the lifted product, annotation with the lifted codomain. *)
Lemma o_app_u_S :
  deep_neutral Σ (o_ctx o_u) o_app_S o_napp_S
    (tUp sProp o_U ((tRel 0) {0 := tRel 0})) o_U.
Proof.
  eapply (dn_neutral_app_up Σ _ o_na o_U o_U o_A (tUp sProp o_U (tRel 0))
    (tRel 1) (tRel 0) o_S1 _ _ _ _ o_na o_U sProp sProp o_A (tRel 0)).
  - apply o_whne_app.
  - reflexivity.
  - reflexivity.
  - exact hS1.
  - apply normal_sort_eqb_refl.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - apply o_head_u.
  - apply o_u_type.
  - apply o_A_type.
  - apply o_upQ.
  - apply PCUICNormalForms.normal_form_eqb_refl.
  - apply o_arg.
  - apply o_arg.
Qed.

(** Head at the product with the lifted codomain, same annotation: the plain
    rule, whose comparison is on [nf_prod]. *)
Lemma o_app_t_S :
  deep_neutral Σ (o_ctx o_t) o_app_S o_napp_S
    ((tUp sProp o_U (tRel 0)) {0 := tRel 0}) o_U.
Proof.
  eapply (dn_neutral_app Σ _ o_na o_U o_U o_A (tUp sProp o_U (tRel 0))
    (tRel 1) (tRel 0) o_S1
    _ _ _ _ o_na o_U o_U o_A (tUp sProp o_U (tRel 0))).
  - apply o_whne_app.
  - reflexivity.
  - reflexivity.
  - exact hS1.
  - apply normal_sort_eqb_refl.
  - apply o_head_t.
  - apply o_t_type.
  - apply o_A_type.
  - apply o_upQ.
  - apply PCUICNormalForms.normal_form_eqb_refl.
  - apply o_arg.
  - apply o_arg.
Qed.

(** Head at the product with the lifted codomain, propositional annotation. *)
Lemma o_app_t_p :
  deep_neutral Σ (o_ctx o_t) o_app_p o_napp_p
    ((tUp sProp o_U (tRel 0)) {0 := tRel 0}) o_U.
Proof.
  eapply (dn_neutral_app_low Σ _ o_na o_U sProp o_A (tRel 0) (tRel 1) (tRel 0)
    o_S1 _ _ _ _ o_na o_U o_U o_A (tUp sProp o_U (tRel 0))).
  - apply o_whne_app.
  - reflexivity.
  - reflexivity.
  - exact hS1.
  - reflexivity.
  - reflexivity.
  - exact hle1.
  - apply o_head_t.
  - apply o_t_type.
  - apply o_A_type.
  - apply o_Q.
  - apply PCUICNormalForms.normal_form_eqb_refl.
  - apply o_arg.
  - apply o_arg.
Qed.

(** The two neutral forms are accepted by the strict comparison. *)
Lemma o_napp_eqb : normal_form_eqb Σ o_napp_S o_napp_p = true.
Proof.
  unfold o_napp_S, o_napp_p. cbn [normal_form_eqb el_gen].
  rw ?PCUICNormalForms.normal_sort_eqb_refl. reflexivity.
Qed.

End OutwardLift.
