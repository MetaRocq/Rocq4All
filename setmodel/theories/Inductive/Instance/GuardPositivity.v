(** Runs 336-337: a guard-independent positivity criterion for the direct route.

    [postel_positivity_criterion] states semantic constructor positivity
    ([postel]) directly; it does not depend on the environment, so
    [PositivityStable] is trivial, and [ModelPositivityShape] follows from
    [on_inductive].  Production [wf_ext] transfers to it for every guard
    ([wf_ext_postel], via [postel_of]), so any guard with [GuardSolves] at the
    postel criterion gets the direct route at the production criterion with no
    positivity hypotheses ([production_*]); [LeanReplayDirect] instantiates it
    for the Lean replay guard.  See design/R336-guard-positivity.md. *)

From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPositivityDefault.
From MetaRocq.SetModel Require Import SetTheory SupportedSpec SetModelPositivitySpecification GuardShape PositivityShape ModelAxioms ModelNestedShapeC.
From MetaRocq.SetModel Require Import ConsistencySpec NestedDirectConsistency SupportedTyped GuardInterface.

Module GuardPositivityF (Import Z : IZFU) (Import C : ChoiceOp Z).
Include GuardInterface.GuardInterfaceCore Z C.
Import L.

Definition postel_positivity_criterion : PositivityCriterion :=
  {| positive_inductive _ kn md :=
       forall i body j cd Δ s t,
         nth_error md.(ind_bodies) i = Some body ->
         nth_error body.(ind_ctors) j = Some cd ->
         cd.(cstr_type) = it_mkProd_or_LetIn Δ s t ->
         plain_tel kn Δ ->
         postel kn md i (List.rev Δ) t |}.

#[export] Instance postel_positivity_stable : @PositivityStable postel_positivity_criterion.
Proof. constructor. intros Σ Σ' φ kn md _ h. exact h. Qed.

Lemma postel_accepts_production {cf : checker_flags} {gc : GuardChecker} Σ kn md :
  @positive_inductive (@pcuic_positivity_criterion cf gc) Σ kn md ->
  @positive_inductive postel_positivity_criterion Σ kn md.
Proof.
  cbn. intros h i body j cd Δ s t hn hk e hpl.
  have hb := Alli_nth_error _ _ _ _ _ _ h hn.
  unfold positive_inductive_body in hb. have hc := (@All_nth_error _ _ _ _ _ hb hk). cbn in hc. rw e in hc.
  exact (postel_of _ kn md i _ [] Δ s t eq_refl hpl hc).
Qed.

Lemma wf_postel {cf : checker_flags} {gc : GuardChecker} (Σ : global_env) :
  @wf (@pcuic_positivity_criterion cf gc) cf gc Σ ->
  @wf postel_positivity_criterion cf gc Σ.
Proof. apply wf_production_transfer. exact (postel_accepts_production). Qed.

Lemma wf_ext_postel {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) :
  @wf_ext (@pcuic_positivity_criterion cf gc) cf gc Σ ->
  @wf_ext postel_positivity_criterion cf gc Σ.
Proof. apply wf_ext_production_transfer. exact (postel_accepts_production). Qed.

#[export] Instance postel_model_positivity_shape {cf : checker_flags} {gc : GuardChecker} :
  @ModelPositivityShape cf gc postel_positivity_criterion.
Proof.
  constructor. intros Σ kn md i body j cd _ _ _ hoi hn hk hp.
  destruct (on_inductive_positive hoi) as [staged|hpos].
  - pose proof (f_equal (fun block => nth_error block.(ind_bodies) i) staged) as empty.
    cbn [arities_decl ind_bodies] in empty.
    rw nth_error_map hn in empty. injection empty as empty.
    assert (body.(ind_ctors) = []) as no_ctors by (rw -empty; reflexivity).
    rw no_ctors in hk. destruct j; discriminate.
  - have hb := Alli_nth_error _ _ _ _ _ _ (onInductives hoi) hn.
    destruct (All2_nth_error_Some j cd (onConstructors hb) hk) as [sorts [_ oc]].
    have e : cd.(cstr_type) = it_mkProd_or_LetIn (cd.(cstr_args) ++ md.(ind_params)) _ _
      := ltac:(rw (cstr_eq oc) -it_mkProd_or_LetIn_app; reflexivity).
    have h := hpos i body j cd _ _ _ hn hk e (plain_tel_ctor _ _ _ _ _ _ hp hn hk).
    rw List.rev_app_distr in h. exact h.
Qed.

(** ** The generic direct route ([GuardInterface], [Section Generic]) at the postel
    criterion: [PositivityStable] and [ModelPositivityShape] come from the instances
    above, so no guard-dependent positivity law is assumed. *)
Section PostelGeneric.
Context {cf : checker_flags} {gc : GuardChecker} {spines : bool}
    {GS : @GuardSolves cf gc postel_positivity_criterion spines}.

(** Any guard whose production-criterion [wf_ext] holds: transfer, then the above. *)
Theorem production_consistency (Σ : global_env_ext) na s t :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion cf gc) cf gc Σ ->
  axiom_free Σ.1 -> direct_okb Σ.1 = true ->
  (spines = true -> Forall (fun d => declaration_constructor_fields d.1 d.2) Σ.1.(declarations)) ->
  Sort.is_propositional s = true ->
  @typing cf gc Σ [] t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
Proof.
  intros hr hw.
  exact (@guard_solves_consistency cf gc postel_positivity_criterion _ _ spines GS Σ na s t hr (wf_ext_postel Σ hw)).
Qed.
(** Environment model of a production-criterion environment. *)
Theorem production_env_model (Σ : global_env) :
  Σ.(retroknowledge) = Retroknowledge.empty ->
  @wf (@pcuic_positivity_criterion cf gc) cf gc Σ ->
  axiom_free Σ -> direct_okb Σ = true ->
  (spines = true -> Forall (fun d => declaration_constructor_fields d.1 d.2) Σ.(declarations)) ->
  env_model Σ.
Proof.
  intros hr hw.
  exact (@guard_solves_env_model cf gc postel_positivity_criterion _ _ spines GS Σ hr (wf_postel Σ hw)).
Qed.

(** Typing model of a production-criterion environment. *)
Definition production_typing_model (Σ : global_env_ext)
    (hr : Σ.1.(retroknowledge) = Retroknowledge.empty)
    (hw : @wf_ext (@pcuic_positivity_criterion cf gc) cf gc Σ)
    (ha : axiom_free Σ.1) (hok : direct_okb Σ.1 = true)
    (hf : spines = true -> Forall (fun d => declaration_constructor_fields d.1 d.2) Σ.1.(declarations)) :
    TypingModel Σ :=
  @guard_solves_typing_model cf gc postel_positivity_criterion _ _ spines GS Σ hr (wf_ext_postel Σ hw) ha hok hf.

(** Empty inductives are uninhabited in a production-criterion environment. *)
Theorem production_empty_inductive (Σ : global_env_ext) ind u args t md id :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion cf gc) cf gc Σ ->
  axiom_free Σ.1 -> direct_okb Σ.1 = true ->
  (spines = true -> Forall (fun d => declaration_constructor_fields d.1 d.2) Σ.1.(declarations)) ->
  declared_inductive Σ.1 ind md id -> id.(ind_ctors) = [] ->
  @typing cf gc Σ [] t (tInd ind u args) -> False.
Proof.
  intros hr hw.
  exact (@guard_solves_empty_inductive cf gc postel_positivity_criterion _ _ spines GS Σ ind u args t md id
    hr (wf_ext_postel Σ hw)).
Qed.
End PostelGeneric.

End GuardPositivityF.
