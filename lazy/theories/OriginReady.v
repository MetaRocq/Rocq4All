(* Distributed under the terms of the MIT license. *)
(** * OriginReady.v — typed terms are [origin_ready] (WP-C3(0) of the lazy port)

    [origin_ready_of_typing : wf Σ -> Property1 Σ -> typing Σ Γ t A ->
     origin_ready Σ t], by induction on typing ([typing_ind_env]).  This is the
    hypothesis of [OriginSyntactic.origin_syntactic], so that the syntactic
    origin lemma applies to every term of a typed reduction sequence.

    The three conditions of [origin_ready] (OriginSyntactic.v):
    - no saturated constructor node is applied ([construct_head f = false]):
      [type_App] types the function at a product, and a constructor node is
      typed at its applied inductive [cstr_node_type]; [typing_unique] (through
      [typing_types_comparison]) makes the two convertible, which
      [property1_prod_not_ind] refutes;
    - the branch contexts of a case are the declared ones ([case_shape_ready]):
      [type_Case]'s [case_branch_typing] states [eq_context_upto_names] for the
      declaration of the derivation, which is the declaration of the
      condition by uniqueness of declarations;
    - a fixpoint spine's recursive argument has a relevant domain sort when the
      erased declared type says the binder is relevant ([fix_spine_ready]):
      [fix_argument_binder] (safechecker, from [wf] and [Property1]) relates
      the binder to the sort of any type of the argument, and the argument's
      application node types it at its own domain, sorted at [aa_sdom]. *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedSpine PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICGlobalEnv.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalCertificate PCUICNormalInjectivity
  PCUICComputationalNormalSound PCUICNormalValueInjectivity.
From MetaRocq.SafeChecker Require Import PCUICFixArgumentRelevance.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Lazy Require Import TemplateRed OriginSyntactic.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** The erased telescope binder is the annotated one *)

Lemma tred_telescope_binder_trans k t :
  tred_telescope_binder k (trans t) = telescope_binder k t.
Proof.
  induction t in k |- *; cbn; try reflexivity.
  1: destruct k; [reflexivity|]; apply IHt2.
  1: apply IHt3.
  all: try (destruct (map trans _); reflexivity).
  all: try (destruct prim as [? []]; reflexivity).
  all: repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; reflexivity.
Qed.

Lemma tred_fix_relevance_trans mfix idx :
  tred_fix_relevance (map tred_erased_def mfix) idx =
  option_map binder_relevance
    (match nth_error mfix idx with Some d => telescope_binder d.(rarg) d.(dtype) | None => None end).
Proof.
  unfold tred_fix_relevance. rw nth_error_map.
  destruct (nth_error mfix idx) as [d|]; cbn; [|reflexivity].
  now rw tred_telescope_binder_trans.
Qed.

Section Ready.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

(** ** Saturated nodes are not functions *)

Lemma prod_not_ind_typed {Γ t na sA sB A B i u l} :
  typing Σ Γ t (tProd na sA sB A B) -> typing Σ Γ t (tInd i u l) -> False.
Proof.
  intros hp hi.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hp) as [r hr].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hi) as [r' hr'].
  pose proof (ComputationalSoundness.typing_types_comparison wfΣ hp hi hr) as c.
  exact (property1_prod_not_ind hInj Γ na sA sB A B i u l r r' r hr hr' c).
Qed.

Lemma construct_not_prod {Γ ind k u args na sA sB A B} :
  typing Σ Γ (tConstruct ind k u args) (tProd na sA sB A B) -> False.
Proof.
  intro hp.
  destruct (constructor_principal_type hp) as [md [id [cd [_ [hi _]]]]].
  exact (prod_not_ind_typed hp hi).
Qed.

Lemma ind_not_prod {Γ ind u args na sA sB A B} :
  typing Σ Γ (tInd ind u args) (tProd na sA sB A B) -> False.
Proof.
  intro hp.
  destruct (inversion_tInd (wfΣ := wfΣ) hp) as [md [id [wfΓ [decl [cons inst]]]]].
  pose proof (hs := type_Ind Σ Γ ind u args md id wfΓ decl cons inst).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hp) as [r hr].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hs) as [r' hr'].
  pose proof (ComputationalSoundness.typing_types_comparison wfΣ hp hs hr) as c.
  destruct (property1_product_left hInj Γ Conv na sA sB A B (tSort _) r r' r
    (TypingCertificates.dn_whnf_prod _ _ _ _ _ _ _) (TypingCertificates.dn_whnf_sort _ _ _) hr hr' c) as [? [? [? [? [? [e _]]]]]].
  discriminate e.
Qed.

Lemma construct_head_not_prod f :
  construct_head f = true -> forall Γ na sA sB A B, typing Σ Γ f (tProd na sA sB A B) -> False.
Proof.
  revert f. fix IH 1. intro f. destruct f as [| | | | | | |na0 sA0 sB0 A0 B0 g a| | | | | | | | ]; cbn; try discriminate.
  - intros head Γ ? ? ? ? ? h. exact (IH g head _ _ _ _ _ _ (annotated_app_head h)).
  - intros _ Γ ? ? ? ? ? h. exact (construct_not_prod h).
Qed.

(** ** Arguments of a typed spine *)

Lemma annotated_app_domain {Γ na sA sB A B f a U} :
  typing Σ Γ (tApp na sA sB A B f a) U -> typing Σ Γ A (tSort sA).
Proof.
  clear hInj wfΣ. intro h. remember (tApp na sA sB A B f a) as x eqn:ex.
  induction h; try discriminate; [|exact (IHh1 ex)].
  injection ex as -> -> -> -> -> -> ->.
  clear X. destruct l as [_ [s [hs [e _]]]].
  cbn in e, hs. now subst.
Qed.

Lemma spine_argument_typing {Γ f args T k a} :
  typing Σ Γ (mkApps f args) T -> nth_error args k = Some a ->
  typing Σ Γ a.(aa_arg) a.(aa_dom) × typing Σ Γ a.(aa_dom) (tSort a.(aa_sdom)).
Proof.
  induction args as [|a0 args IH] in f, k, T |- *; intros h e; [destruct k; discriminate|].
  destruct k as [|k]; cbn in h, e.
  - injection e as <-. destruct (annotated_mkApps_head h) as [U hU].
    split; [exact (annotated_app_argument hU)|exact (annotated_app_domain hU)].
  - exact (IH _ _ _ h e).
Qed.

Lemma fix_spine_ready_typed {Γ t T} : typing Σ Γ t T -> fix_spine_ready t.
Proof.
  intros h mfix idx args d a -> declared selected relevant.
  destruct (spine_argument_typing h selected) as [ha hdom].
  destruct (fix_argument_binder wfΣ hInj h declared selected ha hdom) as [na [binder rel]].
  rw tred_fix_relevance_trans declared binder /= in relevant.
  injection relevant as relevant. now rw -rel.
Qed.

End Ready.

(** ** Typed terms are [origin_ready] *)

Lemma ctx_inst_ready {P : context -> term -> term -> Type}
  {Q : term -> Type} {Γ args Δ} :
  ctx_inst (fun Γ t T => P Γ t T × Q t) Γ args Δ -> All Q args.
Proof.
  induction 1 as [|na s t i inst Δ h _ IH|na s b t inst Δ _ IH];
    [constructor|constructor; [exact h.2|exact IH]|exact IH].
Qed.

Lemma All2i_ready {A B} {P : nat -> A -> B -> Type} {Q : B -> Type} n l l' :
  All2i (fun i a b => P i a b × Q b) n l l' -> All Q l'.
Proof. induction 1 as [|i a b l l' h _ IH]; constructor; [exact h.2|exact IH]. Qed.

Theorem origin_ready_of_typing {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) Γ t A :
  typing Σ Γ t A -> origin_ready Σ t.
Proof.
  intro h. revert hInj.
  set (P := fun (Σ : global_env_ext) (Γ : context) (t T : term) => Property1 Σ -> origin_ready Σ t).
  set (Pj := fun (Σ : global_env_ext) (Γ : context) (j : judgment) =>
    Property1 Σ -> option_default (origin_ready Σ) (j_term j) (unit : Type) × origin_ready Σ (j_typ j)).
  change (P Σ Γ t A).
  revert Σ wfΣ Γ t A h.
  apply (typing_ind_env P Pj (fun _ _ => unit)); subst P Pj; cbn beta; intros.
  (* judgments *)
  1:{ destruct X as [htm [s [[_ hs] _]]]. split; [|exact (hs X0)].
      destruct (j_term j); cbn in *; [exact (htm.2 X0)|exact tt]. }
  1: exact tt.
  all: match goal with h : Property1 _ |- _ => rename h into hInj end.
  all: repeat match goal with H : Property1 _ -> _ |- _ => specialize (H hInj) end; cbn in *.
  all: try assumption.
  all: try solve [constructor; first [assumption | match goal with
    | H : _ × origin_ready _ ?x |- origin_ready _ ?x => exact H.2
    | H : origin_ready _ ?x × _ |- origin_ready _ ?x => exact H.1 end]].
  - (* application *)
    constructor; [| |assumption|assumption].
    + destruct (construct_head t) eqn:head; [|reflexivity].
      exfalso. exact (construct_head_not_prod wfΣ hInj t head _ _ _ _ _ _ X3).
    + exact (fix_spine_ready_typed wfΣ hInj (type_App Σ Γ t na A B sA sB u X X1 X3 X5)).
  - constructor. match goal with h : _ |- _ => exact (All_impl (ctx_inst_ready (Q := fun t => Property1 Σ -> origin_ready Σ t) h) (fun a h => h hInj)) end.
  - constructor. match goal with h : _ |- _ => exact (All_impl (ctx_inst_ready (Q := fun t => Property1 Σ -> origin_ready Σ t) h) (fun a h => h hInj)) end.
  - (* case *)
    subst indices ps. pose proof (ctx_inst_ready (Q := fun t => Property1 Σ -> origin_ready Σ t) X3) as hargs. apply All_app in hargs as [hpars hinds].
    constructor.
    + intros md id declared relevant i br cd ebr ecd.
      unshelve eapply declared_inductive_to_gen in isdecl, declared; tea.
      destruct (declared_inductive_inj isdecl declared) as [<- <-].
      destruct (All2i_nth_error X6 ecd ebr) as [eqctx _]. exact eqctx.
    + exact (All_impl hpars (fun a h => h hInj)).
    + exact (All_impl hinds (fun a h => h hInj)).
    + assumption.
    + assumption.
    + exact (All_impl (All2i_ready _ _ _ (All2i_impl X6 (fun i cd br x => (x, x.2.2.1.2)))) (fun br h => h hInj)).
  - (* fixpoint *)
    constructor. eapply All_impl; [exact (All_mix X0 X2)|]. intros d [hty hbody].
    split; [exact (hty hInj).2|exact (hbody hInj).1].
  - constructor. eapply All_impl; [exact (All_mix X0 X2)|]. intros d [hty hbody].
    split; [exact (hty hInj).2|exact (hbody hInj).1].
Qed.
