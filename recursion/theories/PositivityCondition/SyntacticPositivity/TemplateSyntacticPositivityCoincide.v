(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Recursion.Specification Require Import TemplatePositivityCoincideSpecification.
From MetaRocq.Recursion.PositivityCondition.SyntacticPositivity Require Import
  PCUICSyntacticPositivityCorrect TemplateSyntacticPositivity.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICTyping PCUICAlphaAdmissible.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalValueInjectivity.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations TemplateBlockReadback
  TemplateDirectCheckHeads TemplateDirectInductiveCompleteness.

(** Adapt the Template block check to the abstract recursion interface. *)
Definition template_syntactic_positivity_checker : template_positivity_checker :=
  fun _ => check_syntactic_positivity.

(** Flattening an application preserves the occurrence test. *)
Lemma no_block_occurrence_mkApps kn t args :
  no_block_occurrence kn (Ast.mkApps t args) =
  no_block_occurrence kn t && forallb (no_block_occurrence kn) args.
Proof.
  destruct args as [|a args].
  - cbn [Ast.mkApps]. now rw andb_true_r.
  - destruct t; cbn [Ast.mkApps no_block_occurrence]; try reflexivity.
    rw forallb_app. now rw andb_assoc.
Qed.

(** Annotation erasure preserves both presence and absence of the block. *)
Lemma no_block_occurrence_trans kn t :
  no_block_occurrence kn (trans t) = no_ind_occ kn t.
Proof.
  induction t using term_forall_list_ind;
    cbn [trans no_ind_occ no_block_occurrence];
    rw ?no_block_occurrence_mkApps;
    cbn [no_block_occurrence]; autorewrite with map.
  all: try match goal with p : prim_val |- _ => destruct p as [tag []] end.
  all: cbn in *; autorewrite with map;
    unfold test_def, TemplateBasicAst.test_def in *; cbn in *;
    repeat match goal with h : tCasePredProp _ _ _ |- _ => destruct h as [? [? ?]] end;
    unfold tCaseBrsProp, tFixProp in *.
  all: repeat first [reflexivity | assumption |
    match goal with
    | |- andb _ _ = andb _ _ => apply f_equal2
    | |- forallb _ ?xs = forallb _ ?xs =>
      eapply All_forallb_eq_forallb; [eassumption|]; intros ? h; cbn in h; intuition
    end | rw andb_true_r].
  - exact p0.2.
  - eapply All_forallb_eq_forallb; [exact X.2.2|]. intros x h. exact h.
  - exact X.2.1.
  - exact X.1.
Qed.

Lemma erased_application_head t args :
  (AstUtils.decompose_app (Ast.mkApps t args)).1 = (AstUtils.decompose_app t).1.
Proof. destruct args; [reflexivity|]. destruct t; reflexivity. Qed.

Lemma template_positive_argument_unfold kn ninds t :
  positive_argument kn ninds t =
  if no_block_occurrence kn t then true else
  match t with
  | Ast.tProd _ A B => no_block_occurrence kn A && positive_argument kn ninds B
  | Ast.tLetIn _ value A body => no_block_occurrence kn value && no_block_occurrence kn A &&
      positive_argument kn ninds body
  | _ => let '(head, args) := AstUtils.decompose_app t in
      match head with
      | Ast.tInd ind _ => eqb kn ind.(inductive_mind) && (ind.(inductive_ind) <? ninds) &&
          forallb (no_block_occurrence kn) args
      | _ => false
      end
  end.
Proof. destruct t; reflexivity. Qed.

Lemma pcuic_positive_argument_unfold kn ninds t :
  PCUICSyntacticPositivity.positive_argument kn ninds t =
  if no_ind_occ kn t then true else
  match t with
  | tProd _ _ _ A B => no_ind_occ kn A &&
      PCUICSyntacticPositivity.positive_argument kn ninds B
  | tLetIn _ _ value A body _ => no_ind_occ kn value &&
      no_ind_occ kn A && PCUICSyntacticPositivity.positive_argument kn ninds body
  | tInd ind _ args => eqb kn ind.(inductive_mind) && (ind.(inductive_ind) <? ninds) &&
      forallb (no_ind_occ kn) args
  | _ => false
  end.
Proof. destruct t; reflexivity. Qed.

Section TypedCoincidence.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
Variable Σ : PCUICEnvironment.global_env_ext.
Hypothesis wfΣ : wf Σ.
Hypothesis constructor_agreement : Property1 Σ.

(** A function cannot have a saturated inductive type as its application head.
    PCUIC's constructor-agreement property separates its sort from a product. *)
Lemma typed_function_head Γ t na sA sB A B :
  typing Σ Γ t (tProd na sA sB A B) ->
  match (AstUtils.decompose_app (trans t)).1 with Ast.tInd _ _ => False | _ => True end.
Proof.
  induction t using term_forall_list_ind in Γ, na, sA, sB, A, B |- *;
    cbn [trans]; rw ?erased_application_head;
    try exact (fun _ => I).
  - intro typed. apply IHt3 with (1 := (inversion_tApp typed).2.2.1).
  - intro typed.
    destruct (inversion_tInd typed) as [mib [component [local [declared [instance arguments]]]]].
    eapply (positive_type_not_product wfΣ constructor_agreement).
    + apply dpt_sort.
    + eapply type_Ind; eassumption.
    + exact typed.
  - destruct p as [tag []]; exact (fun _ => I).
Qed.

(** Strict positivity of a typed field is invariant under annotation erasure. *)
Lemma positive_argument_trans kn ninds Γ t T :
  typing Σ Γ t T ->
  positive_argument kn ninds (trans t) = PCUICSyntacticPositivity.positive_argument kn ninds t.
Proof.
  induction t using term_forall_list_ind in Γ, T |- *; intro typed;
    rw template_positive_argument_unfold pcuic_positive_argument_unfold no_block_occurrence_trans;
    match goal with |- (if ?b then _ else _) = _ => destruct b eqn:absent end;
    try reflexivity; cbn [trans AstUtils.decompose_app]; rw ?no_block_occurrence_trans;
    try reflexivity.
  - f_equal. exact (IHt2 _ _ (inversion_tProd typed).2).
  - destruct (inversion_tLetIn typed) as [r [_ [_ body]]].
    f_equal. exact (IHt3 _ _ body).
  - pose proof (head := typed_function_head _ _ _ _ _ _ _ (inversion_tApp typed).2.2.1).
    destruct (trans t3); cbn [Ast.mkApps AstUtils.decompose_app] in *;
      try contradiction; try reflexivity.
    match goal with f : Ast.term |- _ => destruct f; cbn in *; try contradiction; reflexivity end.
  - assert (arguments : forallb (no_block_occurrence kn) (map trans args) =
        forallb (no_ind_occ kn) args).
    { rw forallb_map. apply forallb_ext. intro x. apply no_block_occurrence_trans. }
    destruct args; cbn [map Ast.mkApps AstUtils.decompose_app] in *;
      try reflexivity. now rw arguments.
  - destruct args; reflexivity.
  - destruct p as [tag []]; reflexivity.
Qed.

(** Constructor agreement preserves rejection as well as acceptance. *)
Lemma positive_constructor_trans kn ninds component Γ t T :
  typing Σ Γ t T ->
  TemplateSyntacticPositivity.positive_constructor kn ninds component (trans t) =
    PCUICSyntacticPositivity.positive_constructor kn ninds component t.
Proof.
  induction t using term_forall_list_ind in Γ, T |- *; intro typed;
    cbn [trans TemplateSyntacticPositivity.positive_constructor PCUICSyntacticPositivity.positive_constructor
      AstUtils.decompose_app]; rw ?no_block_occurrence_trans; try reflexivity.
  - destruct (inversion_tProd typed) as [[_ [sa [domain _]]] body].
    rw (positive_argument_trans _ _ _ _ _ domain) (IHt2 _ _ body). reflexivity.
  - destruct (inversion_tLetIn typed) as [r [_ [_ body]]].
    rw (IHt3 _ _ body). reflexivity.
  - pose proof (head := typed_function_head _ _ _ _ _ _ _ (inversion_tApp typed).2.2.1).
    destruct (trans t3); cbn [Ast.mkApps AstUtils.decompose_app] in *;
      try contradiction; try reflexivity.
    match goal with f : Ast.term |- _ => destruct f; cbn in *; try contradiction; reflexivity end.
  - assert (arguments : forallb (no_block_occurrence kn) (map trans args) =
        forallb (no_ind_occ kn) args).
    { rw forallb_map. apply forallb_ext. intro x. apply no_block_occurrence_trans. }
    destruct args; cbn [map Ast.mkApps AstUtils.decompose_app] in *;
      try reflexivity.
    cbn [TemplateSyntacticPositivity.positive_constructor AstUtils.decompose_app]. now rw arguments.
  - destruct args; reflexivity.
  - destruct p as [tag []]; reflexivity.
Qed.
End TypedCoincidence.

Local Existing Instance syntactic_positivity_criterion.
Local Existing Instance syntactic_positivity_stable.

Import PCUICEnvironment.

(** Typed candidate constructors agree in both directions. No assumption says
    that the candidate passes either positivity checker. *)
Lemma template_syntactic_constructor_coincides
    {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} :
  forall Σ template_Σ kn mib template_mib i component j ctor,
    let checking_Σ := arities_env (Σ.1, mib.(ind_universes)) kn mib in
    trans_global Σ = Some template_Σ ->
    trans_minductive_body kn mib = Some template_mib ->
    nth_error mib.(ind_bodies) i = Some component ->
    nth_error component.(ind_ctors) j = Some ctor ->
    wf checking_Σ ->
    Property1 checking_Σ ->
    welltyped checking_Σ [] ctor.(cstr_type) ->
    check_constructor kn template_mib i
      (trans_constructor_body kn #|mib.(ind_bodies)| #|mib.(ind_params)|
        (abstract_ind_instance mib) ctor) = true <->
    syntactic_positivity_checker Σ kn mib i ctor.(cstr_type) = true.
Proof.
  intros Σ raw_Σ kn mib raw i component j ctor.
  cbn zeta. intros global_erased erased selected constructed wfΣ agreement [T typed].
  unfold check_constructor,
    syntactic_positivity_checker.
  cbn zeta.
  change (TemplateSyntacticPositivity.positive_constructor kn #|raw.(Ast.Env.ind_bodies)| i
    (Ast.subst (TemplateConversionBlock.template_block_values kn
      (Instance.of_level_instance (abstract_instance raw.(Ast.Env.ind_universes))) raw.(Ast.Env.ind_bodies)) 0
      (trans_constructor_body kn #|mib.(PCUICEnvironment.ind_bodies)|
        #|mib.(PCUICEnvironment.ind_params)|
        (PCUICAst.abstract_ind_instance mib) ctor).(Ast.Env.cstr_type)) = true <->
      PCUICSyntacticPositivity.positive_constructor kn #|mib.(PCUICEnvironment.ind_bodies)|
        i ctor.(PCUICEnvironment.cstr_type) = true).
  rw TemplateConversionBlock.template_subst_block.
  rw (TemplateConversionBlock.template_translated_block_length _ _ _ erased).
  rw (direct_translated_universes _ _ _ erased).
  cbn [trans_constructor_body].
  rw (name_abstract_trans kn #|mib.(PCUICEnvironment.ind_bodies)|
    (PCUICAst.abstract_ind_instance mib) ctor.(PCUICEnvironment.cstr_type) 0).
  rw (positive_constructor_trans _ wfΣ agreement _ _ _ _ _ _ typed).
  reflexivity.
Qed.

Lemma assumption_contextb_trans ctx :
  assumption_contextb (trans_local ctx) = is_assumption_context ctx.
Proof.
  induction ctx as [|[na [value|] A s] ctx ih]; cbn; auto.
Qed.

Theorem template_syntactic_positivity_coincides
    {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} :
  template_positivity_coincides syntactic_positivity_criterion
    template_syntactic_positivity_checker.
Proof.
  intros Σ template_Σ kn mib raw.
  cbn zeta. intros global_erased erased wfΣ agreement typed.
  assert (params : raw.(Ast.Env.ind_params) = trans_local mib.(ind_params)).
  { unfold trans_minductive_body in erased.
    destruct (map_option_out _) eqn:bodies; [now inversion erased|discriminate]. }
  have related := direct_translated_bodies kn mib raw erased.
  assert (index_checks : forallb (fun body => assumption_contextb body.(Ast.Env.ind_indices))
      raw.(Ast.Env.ind_bodies) = forallb (fun body => is_assumption_context body.(ind_indices)) mib.(ind_bodies)).
  { clear -related. induction related as [|p t ps ts head tail ih]; cbn; auto.
    unfold trans_one_ind_body in head. destruct p.(ind_kelim); [|discriminate].
    injection head as <-.
    cbn [Ast.Env.ind_indices]. now rw assumption_contextb_trans ih. }
  assert (constructors : forall i body rawbody,
      nth_error mib.(ind_bodies) i = Some body ->
      trans_one_ind_body kn #|mib.(ind_bodies)| #|mib.(ind_params)|
        (abstract_ind_instance mib) body = Some rawbody ->
      forallb (check_constructor kn raw i) rawbody.(Ast.Env.ind_ctors) =
      forallb (fun ctor => PCUICSyntacticPositivity.positive_constructor kn
        #|mib.(ind_bodies)| i ctor.(cstr_type)) body.(ind_ctors)).
  { intros i body rawbody selected translated.
    unfold trans_one_ind_body in translated. destruct body.(ind_kelim); [|discriminate].
    injection translated as <-. cbn. rw forallb_map.
    apply eq_true_iff_eq.
    split; intro accepted; apply forallb_forall; intros ctor member;
      pose proof (proj1 (forallb_forall _ _) accepted ctor member) as verdict.
    all: destruct (In_nth_error _ _ member) as [j found];
      pose proof (template_syntactic_constructor_coincides Σ template_Σ kn mib raw i body j ctor
        global_erased erased selected found wfΣ agreement (typed i body j ctor selected found)) as agrees;
      tauto. }
  assert (checks : forall i bodies raws,
      (forall j body, nth_error bodies j = Some body -> nth_error mib.(ind_bodies) (i+j) = Some body) ->
      All2 (fun body rawbody => trans_one_ind_body kn #|mib.(ind_bodies)| #|mib.(ind_params)|
        (abstract_ind_instance mib) body = Some rawbody) bodies raws ->
      alli (fun j body => forallb (check_constructor kn raw j) body.(Ast.Env.ind_ctors)) i raws =
      alli (check_inductive_body (fun j ctor => PCUICSyntacticPositivity.positive_constructor kn
        #|mib.(ind_bodies)| j ctor.(cstr_type))) i bodies).
  { intros i bodies raws lookup pair.
    induction pair as [|p t ps ts head tail ih] in i, lookup |- *; cbn; auto.
    assert (selected : nth_error mib.(ind_bodies) i = Some p).
    { replace i with (i + 0) by lia. now apply lookup. }
    unfold check_inductive_body at 1.
    rw (constructors i p t selected head).
    f_equal. apply ih. intros j body found.
    replace (S i + j) with (i + S j) by lia. now apply lookup. }
  change (reflectT (Box (PCUICSyntacticPositivity.check_syntactic_positivity kn mib = true))
    (check_syntactic_positivity kn raw)).
  unfold check_syntactic_positivity, PCUICSyntacticPositivity.check_syntactic_positivity,
    check_mutual_inductive_body.
  rw params assumption_contextb_trans index_checks.
  rw (checks 0 _ _ (fun _ _ found => found) related).
  destruct (_ && _ && _) eqn:checked.
  - constructor. exact (box eq_refl).
  - constructor. intros [impossible]. discriminate.
Qed.
